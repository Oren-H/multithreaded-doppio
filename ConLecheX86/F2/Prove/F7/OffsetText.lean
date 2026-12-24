import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86Text.Version30

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Offset

open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem ocode_eq_text : ocode = ConLecheX86.Text.Version30.fn.defeq_offset := by rfl

theorem lcode_eq_text : lcode = ConLecheX86.Text.Version30.fn.defeq_list := by rfl

section ListRegion

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem defeq_list_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.defeq_list k) {n : Nat}
    (hK : KnotMeets V K n) (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ)) :
    (listC V K n).Meets 0 (Kraken.Labels.label! "defeq_list") :=
  defeq_list_meets_code V K (lcode_eq_text ▸ hk) hK hrefl

end ListRegion

end ConLecheX86.F2.Prove.F7.Offset
