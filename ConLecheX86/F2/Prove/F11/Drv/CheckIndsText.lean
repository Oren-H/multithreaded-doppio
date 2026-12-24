import ConLecheX86.F2.Prove.F11.Drv.CheckInds
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Drv.CheckInds

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckIndsCode (code)

theorem code_eq_textF2 : code = ConLecheX86.Text.F2.fn.ib_check_inds := by rfl

/-- **`ib_check_inds` meets `ciIC T FA nd`.** The code the reader reads from the pinned text of `ib_check_inds`, placed anywhere in any host program, meets `ciIC T FA nd` (M4b's `checkBlockInds mode fe p isRec` at the
tier's context `T.I`, in the F11 form `ibC`), whenever the code at the seven callees meets their contracts at needs
`≤ nd` and `72 + nd ≤ cStackSlack`: the call returns `rax` = the new SHAPE `p1` (in the room, read only) with the
four pushes' view and the new state's image in memory, or ends at a give-up (a callee's, the buffer below the limit
word, `k = 0`). -/
theorem ib_check_inds_meets [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_inds k) (nd nt ng nw na nc nm np : Nat)
    (hle : nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd ∧ na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd)
    (hsl : 72 + nd ≤ cStackSlack)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop)
    (htl : (ConLecheX86.F2.Prove.F11.G2.teleC T nt).Meets 0 (Kraken.Labels.label! "ib_check_tele"))
    (hag : (ConLecheX86.F2.Prove.F11.G2.agreeC T ng).Meets 0 (Kraken.Labels.label! "ib_check_agree"))
    (hws : (withSortIC T nw).Meets 0 (Kraken.Labels.label! "ib_with_sort"))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hca : (ConLecheX86.F2.Prove.F11.G2.capsC T FA nc).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeIC T CR nm).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ConLecheX86.F2.Prove.F11.G2.ovlPushICN T CR np).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (ciIC T FA nd).Meets 0 (Kraken.Labels.label! "ib_check_inds") :=
  ci_meets_code T (code_eq_textF2 ▸ hk) nd nt ng nw na nc nm np hle hsl CR FA htl hag hws hal hca hcm hop

end ConLecheX86.F2.Prove.F11.Drv.CheckInds
