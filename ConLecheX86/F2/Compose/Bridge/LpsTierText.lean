import ConLecheX86.F2.Compose.Bridge.LpsTier
import ConLecheX86.F2.Prove.F9.LpsNodup

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack)
open ConLecheX86.F2.Prove.F9.Arms (CcvI)
open ConLecheX86.Prove.F9.Arms (resZ)
open ConLecheX86.Prove.F9.Arms.BridgeEnv (resZ_of_if getD_slice)
open ConLecheX86.Prove.F9.LpsNodup (lpsNodupRC)
open ConLecheX86.Prove.F1.Decl (lpsWords)
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)

namespace ConLecheX86.F2.Prove.F11.LpsTier

open_if_ns ConLecheX86.Prove.F11
variable [XHost] (T : TierI)

/-- **The result as a consumer uses it**: the pinned text of `lps_nodup`, placed anywhere in any host program,
meets the F11 tier's W form. -/
theorem lpsNodupW_of_text (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_nodup k)
    (hND : ∀ as, K.nodupH as = ConLecheX86.Model.nodupH as) :
    (CcvI.lpsNodupW (T.toCcvR K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  lpsNodupW_of_RC T K hlb hf cap hND (ConLecheX86.F2.Prove.F9.LpsNodup.lps_nodupRO_meets_f2 hk)

end ConLecheX86.F2.Prove.F11.LpsTier
