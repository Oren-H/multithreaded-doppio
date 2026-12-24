import ConLecheX86.F2.Prove.F11.G2.Agree
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.G2.Agree

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_agree := by rfl

variable [XHost] (T : TierI)

/-- **`ib_check_agree` meets its contract (THE RESULT).** The code of the pinned text of `ib_check_agree`, placed anywhere in any host program, meets `agreeC T nd` whenever the code at `ib_open_pis`,
`ib_check_struct_doms` and `lvl_equiv` meets `openPisIC T nd`, `structDomsG T nd` and `lvlEquivK T nd`: the call
returns with M4b's `checkBlockAgree` run from the model state (members 1 .. k-1 against member 0), or ends at a
give-up. -/
theorem ib_check_agree_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k) (nd : Nat)
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (hle : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (agreeC T nd).Meets 0 (Kraken.Labels.label! "ib_check_agree") :=
  ag_meets_code T (code_eq_text ▸ hk) nd hop hsd hle

end ConLecheX86.F2.Prove.F11.G2.Agree
