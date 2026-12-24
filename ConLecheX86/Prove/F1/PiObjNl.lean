import ConLecheX86.Prove.F1.PiObjMem
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open X86WP.Heap.SepProp

/-- The memory after a call whose post opens two ghost values under a pure fact (a copy of `Apply.sat_open2`). -/
theorem nl_sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

variable [XHost]

/-- `nl_sat_open2` under a WP judgement. -/
theorem nl_wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := nl_sat_open2 hm; h a b hφ m hm'

omit [XHost] in
/-- The area of kind `k` keeps its base and capacity through `Tr`. -/
theorem tr_area {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c').b = (areaOf k c).b ∧ (areaOf k c').W.length = (areaOf k c).W.length := by
  obtain ⟨-, -, hI, hR, -⟩ := h
  unfold areaOf
  split
  · exact ⟨hR.1, hR.2.1⟩
  · exact ⟨hI.1, hI.2.1⟩

omit [XHost] in
/-- The area of kind `k` is well formed. -/
theorem ok_area {c : Cells} (k : Nat) (h : c.OK) : (areaOf k c).OK := by
  obtain ⟨-, hI, hR⟩ := h
  unfold areaOf
  split
  · exact hR
  · exact hI

/-- The area of kind `k` is writable. -/
theorem acc_area {S : BitVec 64} {c : Cells} (k : Nat) (h : ObjAcc S c) :
    X86WP.WrOK (areaOf k c).b (8 * (areaOf k c).W.length) := by
  obtain ⟨-, -, -, hI, hR, -⟩ := h
  unfold areaOf
  split
  · exact hR.1
  · exact hI.1

end ConLecheX86.Prove.F1.PiObj
