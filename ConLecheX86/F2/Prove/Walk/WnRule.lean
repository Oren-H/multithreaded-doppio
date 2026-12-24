import ConLecheX86.F2.Prove.Walk.WnSlot
import ConLecheX86.Hand.Memo.TagByte
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.Walk.Wn

variable [XHost]

omit [XHost] in
/-- The place's offset as the text makes it. -/
theorem slotN_reg (key : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((key * 18446744072069020081#64) >>> 26) &&& 2097136#32) = BitVec.ofNat 64 (16 * slotN key) := by
  have h := slotN_off key
  rw [show BitVec.ofInt 64 (-1640531535) = 18446744072069020081#64 by decide] at h
  have hj := slotN_lt key
  simp only [wnSlots] at hj
  generalize BitVec.setWidth 32 ((key * 18446744072069020081#64) >>> 26) &&& 2097136#32 = Y at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

/-- What is beside the place `j`. -/
def numRest (S : BitVec 64) (c : NumSt) (j : Nat) : SepProp :=
  ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ 4294967296#64) ∗ wnHole (S + oWn) c.wn j

omit [XHost] in
theorem numCells_place {S Y : BitVec 64} {c : NumSt} {j : Nat} (hl : c.wn.length = wnWords) (hj : j < wnSlots) (hY : Y = BitVec.ofNat 64 (16 * j)) :
    NumCells S c = ((S + Y + 278921216#64) ↦₆₄ nKey c.wn j) ∗ ((S + Y + 278921224#64) ↦₆₄ c.wn.getD (2 * j + 1) 0#64) ∗ numRest S c j := by
  have h : 2 * j + 1 < c.wn.length := by rw [hl]; simp only [wnWords]; lia
  rw [NumCells, table_open h hY, numRest, nKey]
  ac_rfl

omit [XHost] in
theorem numCells_put {S Y : BitVec 64} {c : NumSt} {j : Nat} (hl : c.wn.length = wnWords) (hj : j < wnSlots) (hY : Y = BitVec.ofNat 64 (16 * j))
    (key : BitVec 64) (res : BitVec 32) :
    NumCells S { c with wn := nPut c.wn j key res } =
      ((S + Y + 278921216#64) ↦₆₄ key) ∗ ((S + Y + 278921224#64) ↦₆₄ putW (c.wn.getD (2 * j + 1) 0#64) 0 .W32 res) ∗ numRest S c j := by
  have h : 2 * j + 1 < c.wn.length := by rw [hl]; simp only [wnWords]; lia
  rw [NumCells, table_put h hY, numRest]
  ac_rfl

theorem place_wr {S Y : BitVec 64} {j : Nat} (hw : WrOK (S + oWn) (8 * wnWords)) (hj : j < wnSlots) (hY : Y = BitVec.ofNat 64 (16 * j)) :
    WrOK (S + Y + 278921216#64) 8 ∧ WrOK (S + Y + 278921224#64) 8 := by
  simp only [wnSlots] at hj
  have h0 := hw.sub (16 * j) 8 (by simp only [wnWords, wnSlots]; lia)
  have h1 := hw.sub (16 * j + 8) 8 (by simp only [wnWords, wnSlots]; lia)
  rw [show S + oWn + BitVec.ofNat 64 (16 * j) = S + Y + 278921216#64 by rw [hY]; unfold oWn; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h0
  rw [show S + oWn + BitVec.ofNat 64 (16 * j + 8) = S + Y + 278921224#64 by rw [hY, ← BitVec.ofNat_add_ofNat]; unfold oWn; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  exact ⟨h0, h1⟩

/-- **The put**: the key and the answer written at the place in `rcx`. -/
theorem wpS_nput {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {j : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hl : c.wn.length = wnWords) (hj : j < wnSlots) (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * j)) (hw : WrOK (S + oWn) (8 * wnWords))
    (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E s (Satisfies (NumCells S { c with wn := nPut c.wn j s.regs.rdx.toBitVec (BitVec.setWidth 32 s.regs.rax.toBitVec) } ∗ F))) :
    wpS (⸨prog|
      movq %rdx, 278921216(%r14,%rcx)
      movl %eax, 278921224(%r14,%rcx)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1⟩ := place_wr hw hj hcx
  have h1' : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921224#64) 4 := by simpa using h1.sub 0 4 (by lia)
  rw [numCells_put hl hj hcx] at h
  rw [numCells_place hl hj hcx] at hP
  simp only [List.cons_append, List.nil_append]
  generalize numRest s.regs.r14.toBitVec c j = Z at h hP
  generalize c.wn.getD (2 * j + 1) 0#64 = v at h hP
  generalize nKey c.wn j = w at hP
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921216#64) ↦₆₄ w))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921224#64) ↦₆₄ v) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by ac_rfl))) ?_
  xstep 2
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

/-- **The probe**: the place's key compared with `rdx`; the cells stay in one piece. -/
theorem wpS_ncmp {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {j : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hl : c.wn.length = wnWords) (hj : j < wnSlots) (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * j)) (hw : WrOK (S + oWn) (8 * wnWords))
    (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with status := Flags.sub (nKey c.wn j) s.regs.rdx.toBitVec } (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog| cmpq %rdx, 278921216(%r14,%rcx)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1⟩ := place_wr hw hj hcx
  rw [numCells_place hl hj hcx] at hP h
  simp only [List.cons_append, List.nil_append]
  generalize numRest s.regs.r14.toBitVec c j = Z at h hP
  generalize c.wn.getD (2 * j + 1) 0#64 = v at h hP
  generalize nKey c.wn j = w at h hP
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921216#64) ↦₆₄ w))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921224#64) ↦₆₄ v) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by ac_rfl))) ?_
  xstep 1
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

/-- **The hit's load**: the answer of the place in `rcx`. -/
theorem wpS_nload {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {j : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hl : c.wn.length = wnWords) (hj : j < wnSlots) (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * j)) (hw : WrOK (S + oWn) (8 * wnWords))
    (hP : P ⊢ NumCells S c ∗ F)
    (h : wpS rest Q E { s with regs := { s.regs with rax := ⟨BitVec.setWidth 64 (BitVec.setWidth 32 (c.wn.getD (2 * j + 1) 0#64))⟩ } }
      (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog| movl 278921224(%r14,%rcx), %eax⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨h0, h1⟩ := place_wr hw hj hcx
  have h1' : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921224#64) 4 := by simpa using h1.sub 0 4 (by lia)
  rw [numCells_place hl hj hcx] at hP h
  simp only [List.cons_append, List.nil_append]
  generalize numRest s.regs.r14.toBitVec c j = Z at h hP
  generalize c.wn.getD (2 * j + 1) 0#64 = v at h hP
  generalize nKey c.wn j = w at h hP
  refine ConLecheX86.F2.Prove.Kept.TagByte.wpS_front (A := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921224#64) ↦₆₄ v))
    (F := ((s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 278921216#64) ↦₆₄ w) ∗ Z ∗ F) (entails_trans hP (Entails.of_eq (by ac_rfl))) ?_
  xstep 1
  refine wpS_conseq (fun m hm => ?_) h
  xsep hm

end ConLecheX86.F2.Prove.Walk.Wn
