import ConLecheX86.F2.Prove.F7.DefeqE
import ConLecheX86.F2.Prove.F7.DefeqTie

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqE

open_if_ns ConLecheX86.Prove
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem defeq_e_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.defeq k)
    (hKE : ∀ fe n e d a b, (K fe n e).defeqE d a b = (K fe n true).defeq d a b)
    (n : Nat) (hd : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (defeqEC V K n).Meets 0 (Kraken.Labels.label! "defeq_e") := by
  obtain ⟨k', hk'⟩ := ConLecheX86.F2.Prove.F7.DefeqTie.at_defeqE hk
  exact defeq_e_meets_code V K hk' hKE n hd

end ConLecheX86.F2.Prove.F7.DefeqE
