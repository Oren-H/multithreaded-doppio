import ConLecheX86.F2.Prove.F9.PinsB.QuotHit
import ConLecheX86.Prove.F9.PinsB.QuotHitText
import ConLecheX86.F2.Tie
import ConLecheX86.Compose.CutTieC3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Model.Builtin (cBIH rdS)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.F1.Decl (quotCode u32At lpsWords LpsAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotHit

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinsB.QuotHit (QA code code_eq_text w32_split w64_split drop4 drop1 mr_split8 region64 rec_bound fc_close cnt_val cnt32 cmp32 mapM_of_getElem lpH lpH_length lpH_get lpH_names)
variable [XHost]

theorem text_eq : ConLecheX86.Text.F2.fn.quot_pin_hit = ConLecheX86.Text.F9A2.fn.quot_pin_hit :=
  ConLecheX86.F2.Tie.Checker5_quot_pin_hit_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_quot_pin_hit_c3

/-- **`quot_hit_at` meets `hitC`**: the code read from the pinned text,
placed anywhere, for every input, every caller's frame and return address; the post is `quotPinHitAtH`.
Relative to `lps_nodup`'s contract and `pin_eqe`'s. -/
theorem quot_hit_at_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.quot_pin_hit k)
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    hitC.Meets 0 (Kraken.Labels.label! "quot_hit_at") :=
  hit_meets_code ((code_eq_text.trans text_eq.symm) ▸ hk) hN hE

end ConLecheX86.F2.Prove.F9.PinsB.QuotHit
