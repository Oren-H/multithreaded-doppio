import ConLecheX86.Prove.F11.MentionsGo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.MentionsAny

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsGo

theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

variable [XHost]

/-- The cuts of `ib_mentions_any`. -/
inductive ACut
  | entry
  | run (g : BitVec 32) (ws : List (BitVec 64))

/-- The registers every cut keeps from the entry `t`. -/
def ARegs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

omit [XHost] in
theorem nc_of {g : BitVec 32} (h : decide (4294967296 ≤ 1 + g.toNat) = false) : g.toNat + 1 < 2 ^ 32 := by
  simp only [decide_eq_false_iff_not] at h
  omega

theorem StackArea.eq' {lo r r' : BitVec 64} (h : StackArea lo r) (e : r = r') : StackArea lo r' := e ▸ h

end ConLecheX86.Prove.F11.MentionsAny
