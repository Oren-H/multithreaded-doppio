import ConLecheX86.FlushCone.Prove.Cap16.RehashStage
import ConLecheX86.FlushCone.Prove.Cap16.StepRehashRoom
import ConLecheX86.Prove.Store.FixMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD room)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs StageV partC)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr M1)

namespace ConLecheX86.Prove.Cap16

variable {I : Iface}

/-- **The first two pure conjuncts of an entry's memory** (BridgeF9's `sat_pure_of`, for two): the stage view
begins with three `⌜⌝` factors and the part's `pre` puts the stack area beside it, so this is the shape. -/
theorem sat_pures_of {φ ψ : Prop} {P Q R : SepProp} {m : Mem 64}
    (h : m ⊨ ((⌜φ⌝ ∗ (⌜ψ⌝ ∗ P)) ∗ Q) ∗ R) : φ ∧ ψ := by
  obtain ⟨hh, hp, -⟩ := h
  simp only [sepConj_assoc] at hp
  simp only [pure_sepConj] at hp
  exact ⟨(show φ ∧ _ from hp).1, (show φ ∧ ψ ∧ _ from hp).2.1⟩

section

variable [XHost] {F : FlushI I} {W : BvarView I}

end

end ConLecheX86.Prove.Cap16
