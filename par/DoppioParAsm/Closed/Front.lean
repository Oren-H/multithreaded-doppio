import DoppioParAsm.Release.ClFold
import ConLecheX86.F2.Compose.TopBF
import ConLecheX86.F2.Compose.Values.HpgPlugged

/-!
# The front of `cl_fold`, from the release

`cl_fold_claim_with` takes three theorems of the release as a hypothesis (`Rest`). Two of them, about the front `fr_main`, are put in
here (`TopBF.fRec2P`, `TopBF.hfr2_fRec2P`). What is left of `Rest` is `given`, the contracts of the checker proper.
-/

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)

namespace Doppio.Par.Release

/-- **`Rest` from the contracts of the checker proper alone.** `h64`: Lean's machine words have 64 bits, as the release's headline assumes. -/
noncomputable def rest_of (h64 : System.Platform.numBits = 64)
    (G : ∀ [XHost] [HostOf C R] (a : CallArgs), ConLecheX86.F2.Compose.Supply.RestIMc.Given (ConLecheX86.F2.Compose.ValueM.mapAtOf a) a.b.size) : Rest where
  given a := G a
  side := ConLecheX86.F2.Compose.TopBF.fRec2P h64
    (ConLecheX86.F2.Compose.Values.HpaLine.hpa_of_line ConLecheX86.F2.Compose.Values.HpgPlugged.hpg_plugged)
  keeps := ConLecheX86.F2.Compose.TopBF.hfr2_fRec2P h64
    (ConLecheX86.F2.Compose.Values.HpaLine.hpa_of_line ConLecheX86.F2.Compose.Values.HpgPlugged.hpg_plugged)

end Doppio.Par.Release

#print axioms Doppio.Par.Release.rest_of
