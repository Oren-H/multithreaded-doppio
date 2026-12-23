-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.RecCheck
import ConLecheX86.Prove.F11.TpdModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ConLeche (CheckMode)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.PartTpd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

variable {σ : Type} [IndCtx σ]
variable (mode : CheckMode) (fe : EnvV) (d : Nat) (names : List Handle) (lvls : Handle)
  (holes pfvs : List Handle)

/-- **One iteration of the loop**: the cons/cons body of `targetParamsDefEq` with the recursive
call abstracted as `k`. -/
noncomputable def tpdStep (a b : Handle) (k : AM σ Bool) : AM σ Bool := do
  let closed ← do
    if (← bvarB coreWalkFuel a) != 0 then pure false
    else if (← bvarB coreWalkFuel b) != 0 then pure false
    else if (← fvarB coreWalkFuel a) > pfvs.length then pure false
    else pure (decide ((← fvarB coreWalkFuel b) ≤ pfvs.length))
  if !closed then pure false
  else
    let ac ← targetCanonParamsF2 pfvs a
    let a' ← targetAbsF2 names lvls holes ac
    let bc ← targetCanonParamsF2 pfvs b
    let b' ← targetAbsF2 names lvls holes bc
    if a' == b' then k
    else
      let _ ← inferTypeCore mode fe checkFuel d a'
      let _ ← inferTypeCore mode fe checkFuel d b'
      if ← isDefEqCore mode fe checkFuel d a' b' then k
      else pure false

noncomputable def tpdRest (a b : Handle) (k : AM σ Bool) : AM σ Bool := do
  let ac ← targetCanonParamsF2 pfvs a
  let a' ← targetAbsF2 names lvls holes ac
  let bc ← targetCanonParamsF2 pfvs b
  let b' ← targetAbsF2 names lvls holes bc
  if a' == b' then k
  else
    let _ ← inferTypeCore mode fe checkFuel d a'
    let _ ← inferTypeCore mode fe checkFuel d b'
    if ← isDefEqCore mode fe checkFuel d a' b' then k
    else pure false

/-! ## 2. The shape equations -/

/-- **The cons/cons arm IS `tpdStep` at the recursive call**: the equation a loop proof rewrites
with. -/
theorem tpd_cons (a b : Handle) (as bs : List Handle) :
    targetParamsDefEqF2 (σ := σ) mode fe d names lvls holes pfvs (a :: as) (b :: bs)
      = tpdStep mode fe d names lvls holes pfvs a b
          (targetParamsDefEqF2 mode fe d names lvls holes pfvs as bs) := rfl

/-! ## 3. The loop's step and its exit, over `List.drop` -/

theorem tpd_drop_succ {as bs : List Handle} {i : Nat} (ha : i < as.length) (hb : i < bs.length) :
    targetParamsDefEqF2 (σ := σ) mode fe d names lvls holes pfvs (as.drop i) (bs.drop i)
      = tpdStep mode fe d names lvls holes pfvs as[i] bs[i]
          (targetParamsDefEqF2 mode fe d names lvls holes pfvs (as.drop (i + 1)) (bs.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, tpd_cons]

section Arms

variable {a b : Handle} {k : AM σ Bool}

end Arms

/-! ## 5. The two compositions a loop invariant needs -/

section Compose

variable {a b : Handle} {k : AM σ Bool}

end Compose

end ConLecheX86.F2.Prove.F11.PartTpd
