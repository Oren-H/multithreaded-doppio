import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.G2.Bound
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Bound
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

theorem code_eq_text : ConLecheX86.Prove.F11.G2.Bound.code = ConLecheX86.Text.F2.fn.ib_check_bound := by rfl

/-! ## Small facts -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
local syntax "xdropB " term : tactic
macro_rules
  | `(tactic| xdropB $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-- `checkBlockBound` at a bounded block is the constructors' check at the block taken as no proposition. -/
theorem bound_eq_ctors (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (h : p.boundedProp = true) :
    @checkBlockBoundF2 RState I mode fe p = @checkBlockCtorsF2 RState I mode fe fe { p with isProp := false } p.members := by
  unfold checkBlockBoundF2; simp only [h, ↓reduceIte]

theorem bound_eq_pure (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (h : p.boundedProp = false) : @checkBlockBoundF2 RState I mode fe p = pure () := by
  unfold checkBlockBoundF2; simp only [h, Bool.false_eq_true, ↓reduceIte]

section Proof

variable [XHost] (T : TierI)

end Proof

end ConLecheX86.F2.Prove.F11.G2.Bound
