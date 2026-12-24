import ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx
import ConLecheX86.Prove.F9.PinsB.OfReduceAxText
import ConLecheX86.F2.Tie
import ConLecheX86.Compose.CutTieC3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env hiding FindArgs FindPre envFindC
open ConLecheX86.F2.Prove.Env (FindArgs FindPre envFindC envFindTableC envFindProjC)
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinCrec
open ConLecheX86.Prove.F9.PinsB hiding PArgs PCells PRep PAcc PSig CArgs cvSig pC
open ConLecheX86.F2.Prove.F9.PinsB (PArgs PCells PRep PAcc PSig CArgs cvSig pC find_rax)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9
open ConLecheX86.Prove.F9.PinsB.CrecV
open ConLecheX86.F2.Prove.F9.PinsB.CrecV (sigV pinCrecVC meets_pinCrecC)
open ConLecheX86.Prove.F9.PinsB.OfReduceAx (pins_reduce pin_nat b0 b1 b2 b3 code code_eq_text model_nat model_bool
  isNat_iff setw32_iff region48 frame_close48 Cut hslot)
variable [XHost]

theorem text_eq : ConLecheX86.Text.F2.fn.of_reduce_ax_ok = ConLecheX86.Text.F9A2.fn.of_reduce_ax_ok :=
  ConLecheX86.F2.Tie.Checker5_of_reduce_ax_ok_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_of_reduce_ax_ok_c3

/-- **`of_reduce_ax_ok` meets `ofReduceAxC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame and return address;
relative to `env_find`'s contract, `pin_crec_ok`'s over pin records of any kind and `pin_cv_ok`'s
(`PinCv.pinCvC`). -/
theorem of_reduce_ax_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.of_reduce_ax_ok k)
    (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hC : pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    ofReduceAxC.Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok") :=
  of_reduce_ax_ok_meets_code ((code_eq_text.trans text_eq.symm) ▸ hk) hF hC hV

end ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx
