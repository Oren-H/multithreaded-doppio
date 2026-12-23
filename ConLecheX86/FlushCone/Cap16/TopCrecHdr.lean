import ConLecheX86.FlushCone.Cap16.TopValueInv
import ConLecheX86.FlushCone.Cap16.RecFrame

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords ListAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue

/-! ## Part A. A record with another `CValH` -/

/-- The record `c` with its `CValH` replaced, its kind's own fields kept. -/
def withCv : CInfoH → CValH → CInfoH
  | .axiomInfo _, w => .axiomInfo w
  | .defnInfo _ x h, w => .defnInfo w x h
  | .thmInfo _, w => .thmInfo w
  | .indInfo _ c, w => .indInfo w c
  | .ctorInfo _ nP nF T, w => .ctorInfo w nP nF T
  | .recInfo _ mI rP isK rs, w => .recInfo w mI rP isK rs

@[simp] theorem cv_withCv (c : CInfoH) (w : CValH) : (withCv c w).cv = w := by cases c <;> rfl

theorem mapCv_withCv (ρ : Handle → Handle) (c : CInfoH) : mapCv ρ c = withCv c (c.cv.mapH ρ) := by
  cases c <;> rfl

theorem kindAt_withCv (ws : List (BitVec 64)) (lim o : Nat) (c : CInfoH) (w : CValH) :
    KindAt ws lim o (withCv c w) = KindAt ws lim o c := by cases c <;> rfl

theorem kTails_withCv (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) (w : CValH) :
    KTails ws o (withCv c w) = KTails ws o c := by cases c <;> rfl

theorem kRuns_withCv (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) (w : CValH) :
    KRuns ws o (withCv c w) = KRuns ws o c := by cases c <;> rfl

/-- The runs of a record read only the length of its level list. -/
theorem tailRuns_withCv (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) (w : CValH)
    (hl : w.lps.length = c.cv.lps.length) : tailRuns ws o (withCv c w) = tailRuns ws o c := by
  cases c <;> simp only [withCv, tailRuns, CInfoH.cv, hl]

/-! ## Part B. The low half of a header word -/

def loJ (o d : Nat) : Nat := 2 * (o + d)

section Lo

variable {ws : List (BitVec 64)} {o d : Nat} {w : BitVec 32}
variable (hj : loJ o d + 1 ≤ 2 * ws.length)
include hj

theorem lo_out (q : Nat) (hq : q ≠ o + d) : (setHalves ws (loJ o d) [w]).getD q 0 = ws.getD q 0 :=
  getD_setHalves_out ws (loJ o d) [w] (by simpa using hj) q
    (by simp only [loJ, List.length_cons, List.length_nil]; omega)

theorem lo_hi : fld ((setHalves ws (loJ o d) [w]).getD (o + d) 0) 32 32 = fld (ws.getD (o + d) 0) 32 32 := by
  rw [getD_halves (setHalves ws (loJ o d) [w]), getD_halves ws, fld_hi, fld_hi,
    halves_getD_out ws (loJ o d) [w] (by simpa using hj) (2 * (o + d) + 1)
      (by simp only [loJ, List.length_cons, List.length_nil]; omega)]

theorem lo_lo : fld ((setHalves ws (loJ o d) [w]).getD (o + d) 0) 0 32 = w.toNat := by
  rw [getD_halves (setHalves ws (loJ o d) [w]), fld_lo]
  have := halves_getD_in ws (loJ o d) [w] (by simpa using hj) 0 (by simp)
  simp only [Nat.add_zero, List.getD_cons_zero] at this
  rw [show 2 * (o + d) = loJ o d from rfl, this]

theorem lo_len : (setHalves ws (loJ o d) [w]).length = ws.length :=
  length_setHalves ws (loJ o d) [w] (by simpa using hj)

/-- **The write of a header half misses the kind part** (`d = 1` or `d = 2`). -/
theorem lo_kAgree {c : CInfoH} (ht : TailsIn ws o c) (hd : d = 1 ∨ d = 2) :
    KAgree ws (setHalves ws (loJ o d) [w]) o c := by
  have hw : ∀ e, e ≠ d → (setHalves ws (loJ o d) [w]).getD (o + e) 0 = ws.getD (o + e) 0 :=
    fun e he => lo_out hj (o + e) (by omega)
  have w0 := hw 0 (by omega)
  simp only [Nat.add_zero] at w0
  refine KAgree.of_out w0 ?_ (hw 3 (by omega)) (hw 4 (by omega)) (hw 5 (by omega)) ?_
  · rcases hd with rfl | rfl
    · rw [hw 2 (by omega)]
    · exact lo_hi hj
  · intro q hq
    have := kRuns_out ht hq
    exact lo_out hj q (by omega)

theorem lo_outside (h6 : 6 ≤ crecSize ws o) (hd : d = 1 ∨ d = 2) (q : Nat)
    (hq : q < o ∨ o + crecSize ws o ≤ q) : (setHalves ws (loJ o d) [w]).getD q 0 = ws.getD q 0 :=
  lo_out hj q (by omega)

theorem lo_w0 (hd : d = 1 ∨ d = 2) : WAgree ws (setHalves ws (loJ o d) [w]) 0 1 :=
  fun q h1 h2 => lo_out hj q (by omega)

/-- A run that lies in the tile (`InTile`) misses the header word `o + d`. -/
theorem lo_run {p n : Nat} (ht : InTile ws o p n) (hd : d = 1 ∨ d = 2) :
    WAgree ws (setHalves ws (loJ o d) [w]) p (p + n) := by
  intro q h1 h2
  refine lo_out hj q ?_
  rcases ht with h | ⟨hp, hn⟩ | ⟨hp, hn⟩ <;> omega

end Lo

variable [X86WP.XHost]

/-! ## Part C. The name -/

/-! ## Part D. The type -/

def rowT (ρ : Handle → Handle) (c : CInfoH) : CInfoH := withCv c { c.cv with type := ρ c.cv.type }

theorem tableAt_rowT (ws : List (BitVec 64)) (p : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    tableAt ws p (rowT ρ c) = tableAt ws p c := by
  cases c <;> rfl

theorem shape_rowT (ρ : Handle → Handle) : ∀ c : CInfoH,
    ConLecheX86.Prove.Env.Laid.Shape c (rowT ρ c)
  | .axiomInfo _ => rfl
  | .defnInfo .. => rfl
  | .thmInfo _ => rfl
  | .ctorInfo .. => rfl
  | .indInfo .. => ⟨rfl, rfl, rfl⟩
  | .recInfo .. => ⟨rfl, rfl⟩

theorem tailRuns_rowT (ws : List (BitVec 64)) (o : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    tailRuns ws o (rowT ρ c) = tailRuns ws o c := by
  unfold rowT; exact tailRuns_withCv _ _ _ _ rfl

/-- The phase after the type does not rename the whole row (an IND's `all` is kept). -/
theorem not_isMapH_rowT : ¬ IsMapH rowT := by
  intro h
  have e := h (fun _ => 1) (.indInfo default { all := [0] })
  simp [rowT, withCv, CInfoH.mapH, IndCapsH.mapH] at e

end ConLecheX86.Prove.Cap16.TopCrec
