import ConLecheX86.F2.Prove.F9.PinsB.QuotPin
import ConLecheX86.F2.Prove.F9.PinsB.QuotHitText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB.QuotHit (QA h0 h1 h2 h3 l0 l1 l2 p0 p1)
open ConLecheX86.F2.Prove.F9.PinsB.QuotHit (hitSig hitC)
open ConLecheX86.Model.Builtin (recBase)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotPin

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinsB.QuotPin (QK codeL codeL_infix Cut)
variable [XHost]

/-- **`quot_lifted` meets `liftedC`** (`rax` = M4a's `quotLiftedH st k cv`): the code read from the pinned text, placed anywhere, for every input, every caller's frame and return address.
Relative to `quot_hit_at`'s callees. -/
theorem quot_lifted_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.quot_pin_hit k)
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted") :=
  let ⟨_, hL⟩ := codeL_infix ((ConLecheX86.Prove.F9.PinsB.QuotHit.code_eq_text.trans
    ConLecheX86.F2.Prove.F9.PinsB.QuotHit.text_eq.symm) ▸ hk)
  lifted_meets_code hL (ConLecheX86.F2.Prove.F9.PinsB.QuotHit.quot_hit_at_meets hk hN hE)

end ConLecheX86.F2.Prove.F9.PinsB.QuotPin
