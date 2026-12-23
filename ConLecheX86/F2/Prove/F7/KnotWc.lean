import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.U5
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfBodyWF2)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.KnotWc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.KnotWc

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The knot view -/

section View

variable [XHost]

end View

section Slots

variable (L2 : Lim2) (mkB : EnvV → Bodies)

end Slots

/-! ## The bodies of the checker's knot -/

section M3

variable (L2 : Lim2)

/-- **The checker's knot** at every view, level and tower: `whnf` and `whnf_core` run the head machine, the comparison unfolds with a limit. It is
the knot over `knotBodiesF2 L2` (`Head.theKnot_bodies`), which the composition's core `knotCoreF2 L2 (knotBodiesF2 L2)` runs. -/
noncomputable abbrev Km (L2 : Lim2) : EnvV → Nat → Bool → KnotH :=
  ConLecheX86.F2.Prove.Head.headKnot L2 ConLecheX86.F2.Prove.Head.wmF (ConLecheX86.F2.Prove.Head.dqF L2)

theorem m3_infer_bodies : ∀ fe, (knotBodiesF2 L2 fe).infer = inferSWBF2 L2 fe ∧ (knotBodiesF2 L2 fe).inferIO = inferIOBF2 fe :=
  ConLecheX86.F2.Prove.Head.bodies_infer L2

/-- `defeq`'s slot: the memo around the comparison's body. -/
theorem m3_defeq_slot : ∀ fe f e d a b, (Km L2 fe (f + 1) e).defeq d a b =
    memoB fe e (fun d a b => ConLecheX86.F2.Prove.Head.dqF L2 fe e (Km L2 fe f e) d a b) d a b :=
  ConLecheX86.F2.Prove.Head.bodies_defeq_slot L2

end M3

/-! ## `KnotMeets` at `Wc` and the model's knot -/

section Entries

variable [XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Entries

end ConLecheX86.F2.Prove.F7.KnotWc
