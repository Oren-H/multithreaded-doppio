import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.NestAnchRead

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Replace
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk

variable (T : TierI)

/-! ## 0. `LiveE`, and the two ways to get it -/

/-- A live handle stays live in every later store. -/
theorem liveE_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hl : LiveE st h) : LiveE st' h := by
  unfold LiveE Store.viewE? at hl ⊢
  cases hn : st.node? h with
  | none => rw [hn] at hl; simp at hl
  | some w =>
    rw [hn] at hl
    cases w with
    | e x => rw [hx.node? hn]; exact hl
    | l _ => simp at hl
    | ls _ => simp at hl
    | n _ => simp at hl
    | s _ => simp at hl
    | bs _ => simp at hl

/-! ## 1. The two runs that make a node: the view and the intern -/

/-! ## 2. `mkAppN`'s answer is live -/

/-! ## 3. The read-back of the holes: every answer is live -/

/-! ## 4. The memo, and the walk -/

/-- **The memo's invariant**: every value it holds is live. It is what the memo-hit case of `replaceFVarsGo`
answers from, and it is written only with answers this file has just proved live. -/
def MemoLive (st : Store) (memo : Std.HashMap Handle Handle) : Prop :=
  ∀ (h r : Handle), memo[h]? = some r → LiveE st r

theorem MemoLive.ext {st st' : Store} (hx : Store.Ext st st') {memo : Std.HashMap Handle Handle}
    (hm : MemoLive st memo) : MemoLive st' memo :=
  fun h r hr => liveE_ext hx (hm h r hr)

section PartB

open ConLecheX86.Prove.F11.Drv.CheckBlock
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry)
open ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc (nestContainer_post)

end PartB

end ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
