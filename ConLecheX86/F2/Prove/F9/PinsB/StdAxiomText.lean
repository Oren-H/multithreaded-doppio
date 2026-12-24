import ConLecheX86.F2.Prove.F9.PinsB.StdAxiom
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.StdAxiom

open_if_ns ConLecheX86.Prove.F9.PinsB.StdAxiom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.StdAxiom

theorem code_eq_text : ConLecheX86.Prove.F9.PinsB.StdAxiom.code = ConLecheX86.Text.F2.fn.std_axiom_ok := by rfl

variable [XHost]

/-- **`std_axiom_ok` meets `stdAxiomC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame and return address;
relative to the contracts of `env_find`, `pin_crec_ok` (`PinCrec.pinCrecC`) and `pin_cv_ok`
(`PinCv.pinCvC`). -/
theorem std_axiom_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.std_axiom_ok k)
    (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hC : ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    stdAxiomC.Meets 0 (Kraken.Labels.label! "std_axiom_ok") :=
  stdAxiom_meets_code (code_eq_text ▸ hk) hF hC hV

end ConLecheX86.F2.Prove.F9.PinsB.StdAxiom
