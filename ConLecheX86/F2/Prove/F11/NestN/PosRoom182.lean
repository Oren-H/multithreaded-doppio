import ConLecheX86.F2.Prove.F11.NestCycleRoom
import ConLecheX86.F2.Prove.F11.NestN.NctxForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx

variable [XHost] (T : TierI)

/-- **The bridge for `ib_check_positivity`**: its signature at `nd'` IS its signature at `nd` with `need`
raised to `48 + nd'`. By `rfl`, and only because `posSig` uses `nd` in `need` alone. -/
theorem posSig_need_bridge (nd nd' : Nat) :
    posSig nd' = { posSig nd with need := 48 + nd' } := rfl

/-- **A larger reservation weakens `posC`.** -/
theorem posC_mono_need {nd nd' : Nat} (hle : nd ≤ nd') {l : Int64}
    (h : (posC T nd).Meets 0 l) : (posC T nd').Meets 0 l := by
  simp only [posC, posSig_need_bridge nd nd']
  exact ConLecheX86.F2.Prove.F11.Nest.ibKWC_mono_need T (posSig nd) _ _ _ (by simp only [posSig]; omega) h

end ConLecheX86.F2.Prove.F11.NestN.Nctx
