import ConLecheX86.FlushCone.Cap16.TopValueInv
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopValue

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame

/-- **A constructor's inductive word rewritten.** -/
theorem crec_ctor {ws : List (BitVec 64)} {o : Nat} {w : BitVec 32} (hj : valJ o + 1 ≤ 2 * ws.length)
    {lim : Nat} {cv : CValH} {np nf : Nat} {ind : Handle}
    (hc : CRecOK ws lim o (.ctorInfo cv np nf ind)) (ht : TailsIn ws o (.ctorInfo cv np nf ind)) :
    CRecOK (setHalves ws (valJ o) [w]) lim o (.ctorInfo cv np nf w.toNat) := by
  obtain ⟨h0, h1, h2, h3, k1, k2, k3, k4⟩ := hc
  have hl : InTile ws o (fld (ws.getD (o + 1) 0) 32 32) (listWords cv.lps.length) := ht.2.1
  refine ⟨h0, ?_, ?_, ?_, ?_, w_hi hj, ?_, ?_⟩
  · rw [w_out hj (o + 1) (by omega)]; exact h1
  · rw [w_out hj (o + 1) (by omega)]; exact ListAt.frame h2 (w_agree hj hl (by omega))
  · rw [w_lo hj]; exact h3
  · rw [w_out hj o (by omega)]; exact k1
  · rw [w_out hj (o + 3) (by omega)]; exact k3
  · rw [w_out hj (o + 3) (by omega)]; exact k4

end ConLecheX86.Prove.Cap16.TopValue
