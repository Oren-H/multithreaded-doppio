-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

@[expose] public section

namespace ConLecheX86.Model

/-- `f` on two optional values. -/
@[inline] def opt2 {α β γ : Type} (f : α → β → γ) : Option α → Option β → Option γ
  | some a, some b => some (f a b)
  | _, _ => none

/-- `f` on three optional values. -/
@[inline] def opt3 {α β γ δ : Type} (f : α → β → γ → δ) :
    Option α → Option β → Option γ → Option δ
  | some a, some b, some c => some (f a b c)
  | _, _, _ => none

end ConLecheX86.Model
