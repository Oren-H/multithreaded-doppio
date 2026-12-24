import ConLecheX86.F2.Prove.Walk.WnSlot
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import ConLecheX86.Hand.Memo.TagByte
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost)
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.Hand.Kept (wnStep)

namespace ConLecheX86.F2.Prove.Walk.Wn

variable [XHost]

theorem wpS_nput {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {i : Place} {e d : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hi : IsPlace i) (hcx : s.regs.rcx.toBitVec = i.off) (hdx : s.regs.rdx.toBitVec = keyN e d c.num)
    (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E s (Satisfies (NumCells S (c.put i e d (BitVec.setWidth 32 s.regs.rax.toBitVec)) ∗ F))) :
    wpS (⸨prog|
      movq %rdx, 278921216(%r14,%rcx,8)
      movl %eax, 278921224(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1, k, a, Z, e1, e2⟩ := place_cells hok hw hwk hi
  rw [e2, ← hdx] at h
  rw [e1] at hP
  rw [← hcx] at h0 h1 h hP
  have h1' : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) 4 := by
    have h := h1.sub 0 4 (by lia)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  simp only [List.cons_append, List.nil_append]
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921216#64) ↦₆₄ k))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) ↦₆₄ a) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) ?_
  xstep 2
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

/-- **The probe**: the place's key compared with `rdx`; the cells stay in one piece. -/
theorem wpS_ncmp {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {j : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hl : c.wn.length = wnWords) (hj : j < wnSlots) (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (2 * j)) (hw : WrOK (S + oWn) (8 * wnWords))
    (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with status := Flags.sub (nKey c.wn j) s.regs.rdx.toBitVec } (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog| cmpq %rdx, 278921216(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have h2 : 2 * j + 1 < c.wn.length := by rw [hl]; simp only [wnWords]; lia
  obtain ⟨h0, -⟩ := place_wr hw hj rfl
  have e1 : NumCells s.regs.r14.toBitVec c = (keyAt s.regs.r14.toBitVec (BitVec.ofNat 64 (2 * j)) ↦₆₄ nKey c.wn j) ∗ (ansAt s.regs.r14.toBitVec (BitVec.ofNat 64 (2 * j)) ↦₆₄ c.wn.getD (2 * j + 1) 0#64) ∗
      (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW c.num) ∗ ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ wnStep) ∗
        wnHole (s.regs.r14.toBitVec + oWn) c.wn j ∗ WkCells s.regs.r14.toBitVec c.wk) := by
    rw [NumCells, table_open h2 rfl]; exact out_own ..
  rw [e1] at hP h
  rw [← hcx] at h0 h hP
  simp only [List.cons_append, List.nil_append]
  generalize (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW c.num) ∗ ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ wnStep) ∗
        wnHole (s.regs.r14.toBitVec + oWn) c.wn j ∗ WkCells s.regs.r14.toBitVec c.wk) = Z at h hP
  generalize c.wn.getD (2 * j + 1) 0#64 = v at h hP
  generalize nKey c.wn j = w at h hP
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921216#64) ↦₆₄ w))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) ↦₆₄ v) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) ?_
  xstep 1
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

/-- **The hit's load**: the answer of the place in `rcx`. -/
theorem wpS_nload {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {j : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hl : c.wn.length = wnWords) (hj : j < wnSlots) (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (2 * j)) (hw : WrOK (S + oWn) (8 * wnWords))
    (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with regs := { s.regs with rax := ⟨BitVec.setWidth 64 (nRes c.wn j)⟩ } } (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog| movl 278921224(%r14,%rcx,8), %eax⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have h2 : 2 * j + 1 < c.wn.length := by rw [hl]; simp only [wnWords]; lia
  obtain ⟨-, h1⟩ := place_wr hw hj rfl
  have e1 : NumCells s.regs.r14.toBitVec c = (keyAt s.regs.r14.toBitVec (BitVec.ofNat 64 (2 * j)) ↦₆₄ nKey c.wn j) ∗ (ansAt s.regs.r14.toBitVec (BitVec.ofNat 64 (2 * j)) ↦₆₄ c.wn.getD (2 * j + 1) 0#64) ∗
      (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW c.num) ∗ ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ wnStep) ∗
        wnHole (s.regs.r14.toBitVec + oWn) c.wn j ∗ WkCells s.regs.r14.toBitVec c.wk) := by
    rw [NumCells, table_open h2 rfl]; exact out_own ..
  rw [e1] at hP h
  rw [← hcx] at h1 h hP
  have h1' : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) 4 := by
    have h := h1.sub 0 4 (by lia)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  simp only [List.cons_append, List.nil_append]
  generalize (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW c.num) ∗ ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ wnStep) ∗
        wnHole (s.regs.r14.toBitVec + oWn) c.wn j ∗ WkCells s.regs.r14.toBitVec c.wk) = Z at h hP
  unfold nRes at h
  generalize c.wn.getD (2 * j + 1) 0#64 = v at h hP
  generalize nKey c.wn j = w at h hP
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) ↦₆₄ v))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921216#64) ↦₆₄ w) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by
      rw [sepConj_assoc, sepConj_assoc, ← sepConj_assoc, sepConj_comm (_ ↦₆₄ w), sepConj_assoc]))) ?_
  xstep 1
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

end ConLecheX86.F2.Prove.Walk.Wn
