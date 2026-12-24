import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.PairMeets2

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProjPair
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

theorem Pair.code_eq_text : Pair.code = ConLecheX86.Text.Version30.fn.defeq_proj_pair := by rfl

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : Loop.UnfoldM)

theorem defeq_proj_pair_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.defeq_proj_pair k) {n : Nat}
    (hc : (Loop.projUC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj")) :
    (Loop.pairUC V K UW n).Meets 0 (Kraken.Labels.label! "defeq_proj_pair") :=
  Pair.defeq_proj_pair_meets_code V K UW (Pair.code_eq_text ▸ hk) hc

end ConLecheX86.F2.Prove.F7.ProjPair
