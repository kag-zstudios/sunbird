//! The chat pane's rich-text entity and GPUI's borrowed-string edit.

use super::{
   ComposerArgs,
   Expr,
   Trace,
   composer_render_args,
   current_view,
   trace,
   unique,
};
use crate::{
   Found,
   index::{
      Func,
      Index,
      Isa,
      Native,
      Op,
      Reg,
      Step,
      Value,
   },
};

const RICH: &[u8] = b"mana_gpui::components::rich_text::state::RichTextState";

fn steps(ix: &Index<'_>, f: &Func<'_>) -> Vec<Step> {
   if ix.isa == Isa::Aarch64 {
      f.flat_steps()
   } else {
      f.steps()
   }
}

/// Mach-O outlines the register saves before calling `Any::type_id` through
/// its vtable. The callee-saved arguments survive that call.
fn callback_steps(ix: &Index<'_>, f: &Func<'_>) -> Vec<Step> {
   let mut result = Vec::new();
   for step in steps(ix, f) {
      if ix.isa == Isa::Aarch64
         && let Op::Call(target) = step.op
         && let Ok(stub) = ix.func(target)
         && stub.size() <= 48
      {
         let body = stub.steps();
         if let Some((last, setup)) = body.split_last()
            && let Native::Arm64(phoenix_hook::arm64::Insn::Br { rn }) = last.native
            && setup
               .iter()
               .any(|s| matches!(s.op, Op::Load { reg, base: 2, offset: 24, size: 8 } if reg == rn))
         {
            result.extend_from_slice(setup);
         }
      }
      result.push(step);
   }
   result
}

#[derive(Clone, Copy, Debug, serde::Deserialize, serde::Serialize)]
pub struct ComposerInput {
   /// The primary editor's `Entity<RichTextState>` in `ChatPaneView`.
   pub editor: usize,
   /// Window's `Rc<Cell<bool>>` observing OS window activation.
   pub active: usize,
   /// `fn(&Entity<RichTextState>, &mut App, &String)`.
   pub insert: usize,
   /// The render drawing the editor, `fn(pane, channel id, ..)` with its
   /// Window and Context in [`Self::args`]. It is the chat bar's button row
   /// until Canary 2.0.101257, where the row only draws the gift button and
   /// the composer's own render draws the editor.
   pub render: usize,
   pub args:   ComposerArgs,
}

/// The caret observes both focus within the editor and window activation.
/// Before logging the pair it reads the activation cell inline or goes
/// through the active-window test and its tracked getter. The observer gets
/// the Window either through its boxed closure (Linux, and macOS from build
/// 100825) or directly as its second argument, and the App either as its
/// fourth argument or behind the Context in its third (Windows 100825).
fn active_window(ix: &Index<'_>) -> Found<usize> {
   let log = b"caret focus state changed";
   let f = ix.literal(log).one("rich-text caret focus change")?;
   let steps = steps(ix, &f);
   let before = steps
      .iter()
      .position(|step| {
         matches!(step.op, Op::Addr { target, .. }
      if ix.image.read(target, log.len()) == Some(log))
      })
      .ok_or("caret focus log")?;
   let windows = [parameter(ix, 0).field(0, 8).field(0, 8), parameter(ix, 1)];
   let apps = [parameter(ix, 3), parameter(ix, 2).field(0, 8)];
   let mut offsets = Vec::new();
   let mut checks = Vec::new();
   let cell = |step: &crate::index::Step, regs: &Trace, window: &Expr| {
      let Op::Load {
         base,
         offset: 16,
         size: 1,
         ..
      } = step.op
      else {
         return None;
      };
      let Expr::Field(owner, field, 8) = regs.get(base) else {
         return None;
      };
      (*owner == *window)
         .then(|| usize::try_from(field).ok())
         .flatten()
   };
   trace(ix, &steps[..before], |step, regs| {
      for window in &windows {
         offsets.extend(cell(step, regs, window));
      }
      if let Op::Call(target) = step.op
         && windows.contains(&argument(ix, regs, 0))
         && apps.contains(&argument(ix, regs, 1))
      {
         checks.push(target);
      }
   });
   for check in checks {
      let f = ix.func(check)?;
      let Some(getter) = f.calls().first().and_then(|&g| ix.func(g).ok()) else {
         continue;
      };
      trace(ix, &getter.steps(), |step, regs| {
         offsets.extend(cell(step, regs, &parameter(ix, 0)));
      });
   }
   unique(offsets, "rich-text window activation cell")
}

/// Where Discord's rich-text editors keep their focus and entity, for telling
/// a focused message box from other inputs while a key is dispatched.
#[derive(Clone, Copy, Debug, serde::Deserialize, serde::Serialize)]
pub struct RichTextFocus {
   /// The caret's focus observer, `fn(&Captures, &mut RichTextState, ..)`,
   /// which runs on every focus change of its editor.
   pub observer: usize,
   /// Where the observer's captures hold `&WeakEntity<RichTextState>`, whose
   /// entity id opens the struct as it opens an `Entity`.
   pub entity:   usize,
   /// `RichTextState`'s `FocusHandle`, which opens with its 8-byte `FocusId`.
   pub handle:   usize,
   /// `Window`'s focused `FocusId`, which reads 0 while nothing has focus.
   pub focused:  usize,
}

/// The caret observer clones its editor's `WeakEntity`, then tests
/// `FocusHandle::is_focused(&state.handle, window)`, which compares the
/// handle's id with the window's.
///
/// Canary 2.0.101257 moved the test into a method on `(state, window, cx)`,
/// which the observer calls.
pub fn focus(ix: &Index<'_>) -> Found<RichTextFocus> {
   let caret = ix
      .literal(b"caret focus state changed")
      .one("rich-text caret focus change")?;
   let state = parameter(ix, 1);
   let window = parameter(ix, 0).field(0, 8).field(0, 8);
   let ((handle, test), observer) = match focus_test(ix, &caret, &state, &window) {
      Ok(test) => (test, caret),
      Err(inlined) => {
         let test = focus_test(ix, &caret, &parameter(ix, 0), &parameter(ix, 1))
            .map_err(|_| inlined)?;
         (test, ix.func(caret_observer(ix, caret.start, &state, &window)?)?)
      },
   };
   let mut clones = Vec::new();
   trace(ix, &steps(ix, &observer), |step, regs| {
      let Op::Call(target) = step.op else { return };
      // arm64 returns the clone through x8, so its source comes first.
      for source in [0, 1] {
         if let Expr::Field(captures, entity, 8) = argument(ix, regs, source)
            && *captures == parameter(ix, 0)
            && entity > 0
            && let Ok(entity) = usize::try_from(entity)
         {
            clones.push((entity, target, usize::from(source)));
         }
      }
   });
   let (entity, clone, source) = clones
      .first()
      .copied()
      .ok_or("rich-text weak entity clone")?;
   if !loads(ix, clone, source, 8) {
      return Err("the weak entity's id no longer opens it".into());
   }
   let mut focused = None;
   trace(ix, &steps(ix, &ix.func(test)?), |step, regs| {
      if focused.is_none()
         && let Op::Load {
            base,
            offset,
            size: 4,
            ..
         } = step.op
         && regs.get(base) == parameter(ix, 1)
      {
         focused = usize::try_from(offset).ok();
      }
   });
   Ok(RichTextFocus {
      observer: observer.start,
      entity,
      handle,
      focused: focused.ok_or("window focus read")?,
   })
}

/// The `is_focused` call in `f` on `&state.handle` and `window`, with the
/// handle's offset.
fn focus_test(ix: &Index<'_>, f: &Func<'_>, state: &Expr, window: &Expr) -> Found<(usize, usize)> {
   let mut tests = Vec::new();
   trace(ix, &steps(ix, f), |step, regs| {
      if let Op::Call(target) = step.op
         && argument(ix, regs, 1) == *window
         && let Expr::Offset(base, handle) = argument(ix, regs, 0)
         && *base == *state
         && let Ok(handle) = usize::try_from(handle)
      {
         tests.push((handle, target));
      }
   });
   unique(tests, "rich-text focus test")
}

/// The observer calling the caret's focus change `method` on its `state` and
/// `window`. Its closure's `FnOnce` shim calls the method the same way, so
/// the observer is the one in a vtable's `call_mut` slot, which follows the
/// shim's pointer where the shim's slot follows the alignment.
fn caret_observer(ix: &Index<'_>, method: usize, state: &Expr, window: &Expr) -> Found<usize> {
   let mut observers = Vec::new();
   for site in ix.call_sites(method) {
      let Some(f) = ix.function(site) else { continue };
      let mut calls = false;
      trace(ix, &steps(ix, &f), |step, regs| {
         calls |= step.at == site
            && argument(ix, regs, 0) == *state
            && argument(ix, regs, 1) == *window;
      });
      let call_mut = ix.image.pointers_to(f.start).into_iter().any(|slot| {
         let word = |back: usize| {
            slot
               .checked_sub(back)
               .and_then(|at| ix.image.read_usize(at))
         };
         word(8).is_some_and(|once| ix.function(once).is_some_and(|g| g.start == once))
            && word(16).is_some_and(usize::is_power_of_two)
      });
      if calls && call_mut {
         observers.push(f.start);
      }
   }
   unique(observers, "rich-text caret observer")
}

/// Whether `func` reads the word at `offset` of its argument `source`, where
/// a `WeakEntity` clone finds the `Weak` it counts.
fn loads(ix: &Index<'_>, func: usize, source: usize, offset: isize) -> bool {
   let Ok(func) = ix.func(func) else {
      return false;
   };
   let mut found = false;
   trace(ix, &steps(ix, &func), |step, regs| {
      found |= matches!(step.op, Op::Load { base, offset: at, size: 8, .. }
         if at == offset && regs.get(base) == parameter(ix, source));
   });
   found
}

fn parameter(ix: &Index<'_>, n: usize) -> Expr {
   ix.isa.arg(n).map_or(Expr::Unknown, Expr::Arg)
}

fn argument(ix: &Index<'_>, regs: &Trace, n: u8) -> Expr {
   ix.isa.arg(usize::from(n)).map_or_else(
      || regs.load(regs.get(ix.isa.sp()), isize::from(n) * 8, 8),
      |arg| regs.get(arg),
   )
}

struct Update {
   editor:   Expr,
   app:      Expr,
   capture:  Expr,
   callback: usize,
   target:   usize,
}

/// GPUI takes an App, an entity, its type name, and a borrowed `FnMut`. The
/// capture contains the user closure, entity, and completion flag.
fn updates(ix: &Index<'_>, f: &Func<'_>, mut visit: impl FnMut(Update)) {
   trace(ix, &steps(ix, f), |step, regs| {
      let Op::Call(target) = step.op else { return };
      let Expr::Imm(name) = argument(ix, regs, 2) else {
         return;
      };
      let Expr::Imm(vtable) = argument(ix, regs, 5) else {
         return;
      };
      let (Ok(name), Ok(vtable)) = (usize::try_from(name), usize::try_from(vtable)) else {
         return;
      };
      let Some(table) = ix.image.read(vtable, 40) else {
         return;
      };
      if ix.image.read(name, RICH.len()) != Some(RICH)
         || argument(ix, regs, 3) != Expr::Imm(RICH.len() as u64)
         || table[8..16] != 24_u64.to_le_bytes()
         || table[16..24] != 8_u64.to_le_bytes()
      {
         return;
      }
      let Some(callback) = ix.image.read_usize(vtable + 32) else {
         return;
      };
      let closure = argument(ix, regs, 4);
      let editor = argument(ix, regs, 1);
      if regs.load(closure.clone(), 8, 8) != editor {
         return;
      }
      visit(Update {
         editor,
         app: argument(ix, regs, 0),
         capture: regs.load(regs.load(closure, 0, 8), 0, 8),
         callback,
         target,
      });
   });
}

/// The author-mention action formats the mention, then inserts that string
/// into the pane's editor with `RichTextState::insert_text(state, ptr, len,
/// cx)`.
fn mention(ix: &Index<'_>) -> Found<(usize, usize, usize)> {
   let f = ix.source("chat/author_mention.rs").one("mention author")?;
   let mut found = Vec::new();
   updates(ix, &f, |update| {
      let Expr::Offset(pane, offset) = update.editor else {
         return;
      };
      if *pane != parameter(ix, 0) || update.app != parameter(ix, 3).field(0, 8) {
         return;
      }
      let Ok(offset) = usize::try_from(offset) else {
         return;
      };
      let Ok(callback) = ix.func(update.callback) else {
         return;
      };
      trace(ix, &callback_steps(ix, &callback), |step, regs| {
         if let Op::Call(insert) = step.op
            && argument(ix, regs, 0) == parameter(ix, 1)
            && let cx @ Expr::Stack(_) = argument(ix, regs, 3)
            && regs.load(cx, 0, 8) == parameter(ix, 3)
         {
            found.push((offset, update.target, insert));
         }
      });
   });
   unique(found, "author mention editor update")
}

/// The editable branch clones the editor from the saved pane argument, then
/// reads that clone as a `RichTextState` entity. The mode switch above it can
/// be an indirect jump table. x86 builds spill the saved pane to a frame slot
/// past that switch and reload it just before taking the editor's address.
fn draws_editor(ix: &Index<'_>, render: &Func<'_>, editor: usize) -> bool {
   let (Some(pane), Some(slot)) = (ix.isa.slot_arg(0), ix.isa.slot()) else {
      return false;
   };
   let Ok(offset) = isize::try_from(editor) else {
      return false;
   };
   let body = steps(ix, render);
   let mut saved = Vec::new();
   let mut homes = Vec::new();
   trace(ix, &body[..body.len().min(95)], |step, regs| {
      if let Op::Move { dst, src } = step.op
         && regs.get(src) == Expr::Arg(pane)
         && ix.isa.caller_saved() & (1 << dst) == 0
      {
         saved.push(Expr::Arg(dst).offset(offset));
         homes.push(dst);
      }
   });
   let frame = |base: Reg| {
      base == ix.isa.sp()
         || match ix.isa {
            Isa::Aarch64 => base == 29,
            Isa::Thumb2 => false,
            #[cfg(desktop_locators)]
            Isa::X86_64 { .. } => base == 5,
         }
   };
   let slots = body
      .iter()
      .filter_map(|step| {
         match step.op {
            Op::Store {
               base,
               offset,
               size: 8,
               value: Value::Reg(reg),
            } if homes.contains(&reg) && frame(base) => Some((base, offset)),
            _ => None,
         }
      })
      .collect::<Vec<_>>();
   body.iter().enumerate().any(|(at, step)| {
      if !matches!(step.op, Op::Offset { offset: n, .. } if n == offset)
         && !matches!(step.op, Op::Imm { value, .. } if value == editor as u64)
      {
         return false;
      }
      let reloaded = match step.op {
         Op::Offset { base: pane, .. } => {
            body[at.saturating_sub(3)..at]
               .iter()
               .rev()
               .find(|s| s.writes & (1 << pane) != 0)
               .and_then(|s| {
                  match s.op {
                     Op::Load {
                        reg,
                        base,
                        offset: slot,
                        size: 8,
                     } if reg == pane && slots.contains(&(base, slot)) => {
                        Some(Expr::Arg(pane).offset(offset))
                     },
                     _ => None,
                  }
               })
         },
         _ => None,
      };
      let mut clone = None;
      let mut read = None;
      trace(ix, &body[at..body.len().min(at + 20)], |s, regs| {
         if let Op::Call(target) = s.op {
            if let Some(out) = clone.take()
               && argument(ix, regs, 0) == out
            {
               read = Some(target);
            } else if saved.contains(&regs.get(pane)) || reloaded.as_ref() == Some(&regs.get(pane))
            {
               clone = Some(regs.get(slot));
            }
         }
      });
      read
         .and_then(|target| ix.func(target).ok())
         .is_some_and(|get| {
            steps(ix, &get).iter().any(|s| {
               matches!(s.op, Op::Addr { target, .. }
            if ix.image.read(target, RICH.len()) == Some(RICH))
            })
         })
   })
}

/// The native update wrapper does all entity leasing and Context management.
///
/// Its only capture is its third argument, a borrowed String. Verify that
/// the callback reads exactly its pointer and length for the mention edit.
pub fn locate(ix: &Index<'_>) -> Found<ComposerInput> {
   let (editor, update_entity, insert_text) = mention(ix)?;
   let (render, args) = editor_render(ix, editor)?;
   let mut wrappers = Vec::new();
   for site in ix.func(update_entity)?.flat_call_sites() {
      let Some(f) = ix.function(site) else { continue };
      if f.size() > 192 {
         continue;
      }
      let calls = steps(ix, &f)
         .into_iter()
         .take_while(|s| s.op != Op::Ret)
         .filter_map(|s| {
            if let Op::Call(t) = s.op {
               Some(t)
            } else {
               None
            }
         })
         .collect::<Vec<_>>();
      if calls != [update_entity] {
         continue;
      }
      updates(ix, &f, |update| {
         if update.editor != parameter(ix, 0)
            || update.app != parameter(ix, 1)
            || update.capture != parameter(ix, 2)
            || update.target != update_entity
         {
            return;
         }
         let Ok(callback) = ix.func(update.callback) else {
            return;
         };
         let string = parameter(ix, 0).field(0, 8).field(0, 8);
         trace(ix, &callback_steps(ix, &callback), |step, regs| {
            if step.op == Op::Call(insert_text)
               && argument(ix, regs, 0) == parameter(ix, 1)
               && argument(ix, regs, 1) == string.clone().field(8, 8)
               && argument(ix, regs, 2) == string.clone().field(16, 8)
            {
               wrappers.push(f.start);
            }
         });
      });
   }
   Ok(ComposerInput {
      editor,
      active: active_window(ix)?,
      insert: unique(wrappers, "borrowed composer insert")?,
      render,
      args,
   })
}

/// The render that draws the pane's editor at `editor`, the chat bar's
/// button row or a render naming the `composer-field` element, and the
/// slots it takes its Window and Context in.
fn editor_render(ix: &Index<'_>, editor: usize) -> Found<(usize, ComposerArgs)> {
   let mut candidates = vec![crate::locate::composer::composer_buttons(ix)?];
   candidates.extend(ix.literal(b"composer-field").into_iter().map(|f| f.start));
   candidates.sort_unstable();
   candidates.dedup();
   let current_view = current_view(ix)?;
   let mut found = Vec::new();
   for start in candidates {
      let render = ix.func(start)?;
      if draws_editor(ix, &render, editor) {
         found.push((start, composer_render_args(ix, &render, current_view)?));
      }
   }
   if found.is_empty() {
      return Err(format!("no composer render draws the mention action's editor at {editor:#x}"));
   }
   unique(found, "composer editor render")
}
