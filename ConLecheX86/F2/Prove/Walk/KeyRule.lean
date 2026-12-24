import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.F2.Prove.Walk.KeyMemo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost)
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.Hand.Kept (wnStep)

namespace ConLecheX86.F2.Prove.Walk.Wn.Key

theorem place_reg (k : BitVec 64) : ∃ j, j < wnSlots ∧ BitVec.setWidth 64 (BitVec.setWidth 32 ((k * 18446744072069020081#64) >>> 29) &&& 262142#32) = BitVec.ofNat 64 (2 * j) := by
  generalize BitVec.setWidth 32 ((k * 18446744072069020081#64) >>> 29) = y
  refine ⟨y.toNat / 2 % 2 ^ 17, by unfold wnSlots; exact Nat.mod_lt _ (by decide), ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (262142#32).toNat = (2 ^ 17 - 1) <<< 1 by decide, ConLecheX86.Prove.Store.and_mask, BitVec.toNat_ofNat]
  have := y.isLt
  lia

section
variable [XHost]

theorem place_cellsK {S : BitVec 64} {c : NumSt} (hok : NumOK c) (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) {i : Place} (hi : IsPlace i) :
    WrOK (keyAt S i.off) 8 ∧ WrOK (ansAt S i.off) 8 ∧
      ∃ (k a : BitVec 64) (Z : SepProp), NumCells S c = (keyAt S i.off ↦₆₄ k) ∗ (ansAt S i.off ↦₆₄ a) ∗ Z ∧
        ∀ (k' : BitVec 64) (res : BitVec 32), NumCells S (putK c i k' res) = (keyAt S i.off ↦₆₄ k') ∗ (ansAt S i.off ↦₆₄ putW a 0 .W32 res) ∗ Z := by
  cases i with
  | own j =>
    have hj : j < wnSlots := hi
    have h : 2 * j + 1 < c.wn.length := by rw [hok.len]; simp only [wnWords]; lia
    obtain ⟨w1, w2⟩ := place_wr hw hj rfl
    refine ⟨w1, w2, nKey c.wn j, c.wn.getD (2 * j + 1) 0#64,
      ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ wnStep) ∗ wnHole (S + oWn) c.wn j ∗ WkCells S c.wk, ?_, ?_⟩
    · rw [NumCells, table_open h rfl]; exact out_own ..
    · intro k' res
      show NumCells S { c with wn := nPut c.wn j k' res } = _
      rw [NumCells, table_put h rfl]; exact out_own ..
  | far p =>
    have h : IsSlot c.wk.tab p := WkPlace.slot hi hok.wk
    obtain ⟨w1, w2⟩ := hwk.slot hi
    refine ⟨w1, w2, kW c.wk.tab p, aW c.wk.tab p,
      ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ wnStep) ∗ ((S + oWn) ↦₆₄* c.wn) ∗ wkRest S c.wk p, ?_, ?_⟩
    · rw [NumCells, wkCells_open S h]; exact out_far ..
    · intro k' res
      show NumCells S { c with wk := { c.wk with tab := putKA c.wk.tab p k' (ansW (aW c.wk.tab p) res) } } = _
      rw [NumCells, wkCells_put S h]; exact out_far ..

theorem wpS_putK {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {i : Place}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hi : IsPlace i) (hcx : s.regs.rcx.toBitVec = i.off)
    (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E s (Satisfies (NumCells S (putK c i s.regs.rdx.toBitVec (BitVec.setWidth 32 s.regs.rax.toBitVec)) ∗ F))) :
    wpS (⸨prog|
      movq %rdx, 278921216(%r14,%rcx,8)
      movl %eax, 278921224(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1, k, a, Z, e1, e2⟩ := place_cellsK hok hw hwk hi
  rw [e2] at h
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

theorem wpS_putK1 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {i : Place}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hi : IsPlace i) (hcx : s.regs.rcx.toBitVec = i.off)
    (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with regs := { s.regs with rdx := ⟨BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rax.toBitVec + 1#64))⟩ } }
      (Satisfies (NumCells S (putK c i s.regs.rdx.toBitVec (BitVec.setWidth 32 (s.regs.rax.toBitVec + 1#64))) ∗ F))) :
    wpS (⸨prog|
      movq %rdx, 278921216(%r14,%rcx,8)
      leal 1(%rax), %edx
      movl %edx, 278921224(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1, k, a, Z, e1, e2⟩ := place_cellsK hok hw hwk hi
  rw [e2] at h
  rw [e1] at hP
  rw [← hcx] at h0 h1 h hP
  have h1' : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) 4 := by
    have h := h1.sub 0 4 (by lia)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  simp only [List.cons_append, List.nil_append]
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921216#64) ↦₆₄ k))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 278921224#64) ↦₆₄ a) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) ?_
  xstep 3
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

theorem wpS_ask {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt}
    (h14 : s.regs.r14.toBitVec = S) (hl : c.wn.length = wnWords) (hw : WrOK (S + oWn) (8 * wnWords)) (hP : P ⊢ NumCells S c ∗ F)
    (h : ∀ j, j < wnSlots → wpS rest Q E { s with regs := { s.regs with rcx := ⟨(Place.own j).off⟩ }, status := Flags.sub (nKey c.wn j) s.regs.rdx.toBitVec }
      (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog|
      imulq $-1640531535, %rdx, %rcx
      shrq $29, %rcx
      andl $262142, %ecx
      cmpq %rdx, 278921216(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  obtain ⟨j, hj, he⟩ := place_reg s.regs.rdx.toBitVec
  have h := h j hj
  simp only [List.cons_append, List.nil_append]
  xstep 3
  rw [he]
  exact wpS_ncmp (S := S) (c := c) (j := j) (F := F) h14 hl hj rfl hw hP h

theorem wpS_ask0 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {e : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hN1 : 1 ≤ c.num) (hdi : s.regs.rdi.toBitVec.toNat = e) (he : e < 2 ^ 32)
    (hS : RdOK (S + 3640#64) 4) (hw : WrOK (S + oWn) (8 * wnWords)) (hP : P ⊢ NumCells S c ∗ F)
    (h : ∀ j, j < wnSlots → wpS rest Q E { s with regs := { s.regs with rcx := ⟨(Place.own j).off⟩, rdx := ⟨keyP e 0 c.num⟩ }, status := Flags.sub (nKey c.wn j) (keyP e 0 c.num) }
      (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog|
      movl 3640(%r14), %edx
      shlq $32, %rdx
      addq %rdi, %rdx
      imulq $-1640531535, %rdx, %rcx
      shrq $29, %rcx
      andl $262142, %ecx
      cmpq %rdx, 278921216(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have hk : s.regs.rdi.toBitVec + BitVec.setWidth 64 (numW c.num) <<< 32 = keyP e 0 c.num := by
    unfold numW
    rw [BitVec.add_comm]
    exact keyP_reg0 hN1 hok.num he hdi
  have hrd : X86WP.MemRd (Satisfies P) (s.regs.r14.toBitVec + 3640#64) .W32 (numW c.num) :=
    MemRd.of_pts32 (entails_trans hP (Entails.of_eq (by unfold NumCells; rw [sepConj_assoc])))
  simp only [List.cons_append, List.nil_append]
  xstep 3
  rw [hk]
  clear hk hrd
  generalize keyP e 0 c.num = K at h ⊢
  obtain ⟨j, hj, he⟩ := place_reg K
  have h := h j hj
  xstep 3
  rw [he]
  exact wpS_ncmp (S := s.regs.r14.toBitVec) (c := c) (j := j) (F := F) rfl hok.len hj rfl hw hP h

end

end ConLecheX86.F2.Prove.Walk.Wn.Key
