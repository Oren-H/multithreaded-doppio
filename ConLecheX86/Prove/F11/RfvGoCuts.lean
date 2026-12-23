import ConLecheX86.Prove.F11.HoleMStable
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.Bits
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import ConLecheX86.Prove.Walk.LiftModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rfv.GoM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

/-! ## The ghost state -/

variable [XHost]

/-! ## The entry's facts -/

/-! ## The registers and the memory at the cuts -/

/-! ## How a region leaves the function -/

omit [XHost] in
theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

/-! ## The stack -/

/-! ## The memo key and slot -/

end ConLecheX86.Prove.F11.Rfv.GoM

namespace ConLecheX86.Prove.F11.Rfv.GoM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

/-! ## Opening a callee's post in the continuation -/

/-! ## The fields the text reads -/

end ConLecheX86.Prove.F11.Rfv.GoM
