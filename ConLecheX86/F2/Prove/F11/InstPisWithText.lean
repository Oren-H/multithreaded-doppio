import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.InstPis

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.InstPis
open_if_ns ConLecheX86.F2.Prove.F11

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_inst_pis_with := by rfl

/-- **`ib_inst_pis_with` meets its contract (THE RESULT).** The code the reader reads from the pinned text of
`ib_inst_pis_with`, placed anywhere in any host program, meets `ipwC T nd`
whenever the code at `inst1_m` meets `inst1K T.V nd`: for every model state the bytes stand for (`KRep`), every term `e` and every read-only list of
`n` live handles at `p`, the call returns with M4b's `instPisWith as e` run from that state at the tier's context
(`rax` = its handle, or 0 for `none`; its end state's image in memory; the list handed back unchanged; the room
unchanged), or ends at a give-up. -/
theorem ib_inst_pis_with_meets [XHost] (T : TierI) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_inst_pis_with k)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") :=
  ipw_meets_code T (code_eq_text ▸ hk) nd hi1

end ConLecheX86.F2.Prove.F11.InstPis
