import ConLecheX86.Prove.F5.InstLiftGoCuts
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

/-- A goal printer (development only). -/
syntax "ilshow" : tactic
macro_rules
  | `(tactic| ilshow) => `(tactic| all_goals (run_tac do
      let g ← Lean.Elab.Tactic.getMainGoal
      g.withContext do
        let mut hs : Lean.MessageData := m!""
        for d in (← Lean.getLCtx) do
          if d.userName.hasMacroScopes && !d.isImplementationDetail then
            hs := hs ++ m!"\n  {d.userName} : {d.type}"
        Lean.logInfo m!"--- HYPS {hs}\n--- GOAL {← g.getType}"))

variable [XHost]

omit [XHost] in
theorem il_af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem il_af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem il_af_frame {Q R : SepProp} : (Q ∗ R) ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
/-- The three offsets of the slot from the area's address, with no wrap. -/
theorem il_slot_offs {rc wbase : BitVec 64} {j : Nat} (hr : rc.toNat = wbase.toNat + 16 * j)
    (hnw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) (hj : 2 * j + 1 < aWords) :
    (rc - wbase).toNat = 16 * j ∧ (rc + 8#64 - wbase).toNat = 16 * j + 8 ∧
      (rc + 12#64 - wbase).toNat = 16 * j + 12 := by
  simp only [aWords, kWords] at *
  have := wbase.isLt
  refine ⟨?_, ?_, ?_⟩ <;> simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

omit [XHost] in
/-- The slot index of kind 4 lies in the area. -/
theorem il_slot_lt (t : MachineData) : 2 * slotIx t + 1 < aWords := by
  have := slotOf_lt (keyOf t)
  unfold slotIx kslot ilKind; simp only [kSlots, aWords, kWords] at *; omega

omit [XHost] in
theorem il_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

/-- The top `n` bytes of a reservation and the return cell above them are readable and writable. -/
theorem il_stack_top {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by omega); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by omega); rwa [key j hj] at this

/-- The return cell is readable. -/
theorem il_ret_rd {dd : Nat} {r : BitVec 64} (h : StackAt dd r) : RdOK r 8 := by
  have h1 := (il_stack_top h (Nat.zero_le dd)).1
  simpa using h1

end ConLecheX86.Prove.F5.InstLift.Go
