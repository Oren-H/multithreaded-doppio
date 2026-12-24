import ConLecheX86.F2.Prove.F11.G2.Tele
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.Tele

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_tele := by rfl

section Proof

variable [XHost] (T : TierI)

/-- **`ib_check_tele` meets its contract (THE RESULT).** The code the reader reads from the pinned text
`ib_check_tele.s`, placed anywhere in any host program, meets `teleC T nd` whenever the code at
`check_constant_val` and `ib_strip_pis_body` meets theirs: for every model state the bytes stand for (`KRep`),
every SHAPE record at `rdi` and member `i` (its MS entry at `rsi`), the call returns with M4b's
`checkBlockTele mode fe nP ms` run from that state (`rax` the level of the former's sort, a level that decodes),
or ends at a give-up. -/
theorem ib_check_tele_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k) (nd : Nat)
    (hcv : (ccvIC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body")) :
    (teleC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tele") :=
  tele_meets_code T (code_eq_text ▸ hk) nd hcv hsp

end Proof

end ConLecheX86.F2.Prove.F11.G2.Tele
