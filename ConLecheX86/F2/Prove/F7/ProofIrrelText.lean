import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.G7eIrrelText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProofIrrel

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ProofIrrel
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem proof_irrel_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.proof_irrel k) (n : Nat)
    (hK : KnotMeets V K n) (hlv : (lvlEquivC V n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hLZ : LZeroSlot V) :
    (armC V K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel") :=
  proofIrrel_meets_code V K (code_eq_text ▸ hk) n hK hlv hLZ

end ConLecheX86.F2.Prove.F7.ProofIrrel
