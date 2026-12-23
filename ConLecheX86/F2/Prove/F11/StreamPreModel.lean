import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable {σ : Type} [IndCtx σ]

theorem ite_bindAM {α β : Type} (c : Prop) [Decidable c] (x y : AM σ α) (f : α → AM σ β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

/-- **`recTyCheck` is `streamPre`, then its own part.** -/
theorem recTyCheck_eq (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (n : Nat) (s g : Handle) :
    (recTyCheckF2 mode fe lps n s g : AM σ Unit) = (do
      streamPre "the type of the recursor" fe lps s g
      let st ← inferTypeCore mode fe checkFuel 0 s
      let _ ← ensureSortCore mode fe checkFuel 0 st
      let so ← openPisAtFvarsFF2 n s 0
      let go ← openPisAtFvarsFF2 n g 0
      recTyOpened mode fe n so go) := by
  delta recTyCheckF2 streamPre
  simp only [bind_assoc, ite_bindAM, pure_bind]
  rfl

/-- **`ruleAgree` is `streamPre`, then its own part.** -/
theorem ruleAgree_eq (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (s g : Handle) :
    (ruleAgreeF2 mode fe lps s g : AM σ Unit) = (do
      streamPre "the recursor's rule" fe lps s g
      let ts ← inferTypeCore mode fe checkFuel 0 s
      let tg ← inferTypeCore mode fe checkFuel 0 g
      unless ← isDefEqCore mode fe checkFuel 0 ts tg do
        fail (.invalid "")
      unless ← isDefEqCore mode fe checkFuel 0 s g do
        fail (.invalid "")) := by
  delta ruleAgreeF2 streamPre
  simp only [bind_assoc, ite_bindAM, pure_bind]
  rfl

end ConLecheX86.F2.Prove.F11
