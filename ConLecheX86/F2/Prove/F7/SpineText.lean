import ConLecheX86.F2.Prove.F7.Spine
import ConLecheX86Text.Version29

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Spine

open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-- The hand-written blocks are the reader's reading of the pinned text's `defeq_spine.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.defeq_spine := by rfl

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem defeq_spine_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq_spine k) {n : Nat}
    (hK : KnotMeets V K n)
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hlel : (lelC V).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    (spineC V K n).Meets 0 (Kraken.Labels.label! "defeq_spine") :=
  defeq_spine_meets_code V K (code_eq_text ▸ hk) hK hrefl hlel

end ConLecheX86.F2.Prove.F7.Spine
