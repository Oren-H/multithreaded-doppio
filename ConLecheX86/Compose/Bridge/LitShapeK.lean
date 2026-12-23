import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.Words32Bridge
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G4.LsDecNs
import ConLecheX86.Prove.F1.ApplyLN
import ConLecheX86.Prove.F11.G4.LitShapeChain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View
open ConLecheX86.Prove.F11
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)
open ConLecheX86.Compose.Bridge.WalkFuelK (ent_of_eq)

namespace ConLecheX86.Compose.Bridge.LitShapeK

/-- The entry's memory: the knot's cells and words are the pin cells and the frame, the list and the stack stay. -/
theorem pre_ent {K W P F X M : SepProp} (h : K ∗ W = P ∗ F) : K ∗ W ∗ X ∗ M ⊢ (P ∗ X ∗ M) ∗ F := by
  rw [← sepConj_assoc, h]
  exact ent_of_eq (by ac_rfl)

/-- The return's memory, the same equation read backwards. -/
theorem post_ent {K W P F X M : SepProp} (h : K ∗ W = P ∗ F) : P ∗ X ∗ M ∗ F ⊢ K ∗ W ∗ X ∗ M := by
  rw [← sepConj_assoc K W, h]
  exact ent_of_eq (by ac_rfl)

/-- `PinsB.resB` on 64 bits as the knot's number. -/
theorem resB_toNat {b : Bool} {s : MachineData} (h : ConLecheX86.Prove.F9.PinsB.resB b s) :
    s.regs.rax.toBitVec.toNat = b.toNat := by
  unfold ConLecheX86.Prove.F9.PinsB.resB at h
  cases b <;> simp [h]

variable [XHost]

end ConLecheX86.Compose.Bridge.LitShapeK
