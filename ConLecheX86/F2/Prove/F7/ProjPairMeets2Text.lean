import ConLecheX86.F2.Prove.F7.ProjPairMeets2
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.ProjPair

open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.QuickDefeq
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace Proj

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.lazy_delta_proj := by rfl

end Proj

section ProjProof

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : Loop.UnfoldM)

theorem lazy_delta_proj_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lazy_delta_proj k) {n : Nat}
    (hstep : (Loop.stepUC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_step"))
    (hrp : (rpC V K n).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hdefeq : (ConLecheX86.F2.Prove.F7.defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (Loop.projUC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj") :=
  Proj.lazy_delta_proj_meets_code V K UW (Proj.code_eq_text ▸ hk) ⟨hstep, hrp, hdefeq⟩

end ProjProof

end ConLecheX86.F2.Prove.F7.ProjPair
