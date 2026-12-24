import ConLecheX86.F2.Prove.F11.RfvGoREntry
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Prove.Walk.Wn (keyP keyP_toNat numW numW_toNat NumSt NumOK NumCells wnSlots wnWords oWn nKey Place wpS_ncmp)
open ConLecheX86.F2.Prove.Walk.Wn.Key (place_reg)

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM

theorem key_lea {N l e : Nat} {r12 rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hl : l ≤ 65534) (he : e < 2 ^ 32) (h12 : r12.toNat = l) (hdi : rdi.toNat = e) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (numW N) + r12 - 65534#64)) <<< 32 + rdi = keyP e (65534 - l) N := by
  have hn := numW_toNat hN
  apply BitVec.eq_of_toNat_eq
  rw [keyP_toNat he (by lia) hN1 hN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, hn, h12, hdi,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  lia

theorem key_lea' {N l e : Nat} {r12 rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hl : l ≤ 65534) (he : e < 2 ^ 32) (h12 : r12.toNat = l) (hdi : rdi.toNat = e) :
    rdi + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (numW N) + r12 - 65534#64)) <<< 32 = keyP e (65534 - l) N := by
  rw [BitVec.add_comm]
  exact key_lea hN1 hN hl he h12 hdi

variable [XHost]

theorem wpS_askL {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {e l : Nat}
    (h14 : s.regs.r14.toBitVec = S) (hok : NumOK c) (hN1 : 1 ≤ c.num) (hl : l ≤ 65534) (hdi : s.regs.rdi.toBitVec.toNat = e) (he : e < 2 ^ 32) (h12 : s.regs.r12.toBitVec.toNat = l)
    (hS : RdOK (S + 3640#64) 4) (hw : WrOK (S + oWn) (8 * wnWords)) (hP : P ⊢ NumCells S c ∗ F)
    (h : ∀ j, j < wnSlots → wpS rest Q E { s with regs := { s.regs with rcx := ⟨(Place.own j).off⟩, rdx := ⟨keyP e (65534 - l) c.num⟩ }, status := Flags.sub (nKey c.wn j) (keyP e (65534 - l) c.num) }
      (Satisfies (NumCells S c ∗ F))) :
    wpS (⸨prog|
      movl 3640(%r14), %edx
      leal -65534(%rdx,%r12), %edx
      shlq $32, %rdx
      addq %rdi, %rdx
      imulq $-1640531535, %rdx, %rcx
      shrq $29, %rcx
      andl $262142, %ecx
      cmpq %rdx, 278921216(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have hk := key_lea' hN1 hok.num hl he h12 hdi
  have hrd : X86WP.MemRd (Satisfies P) (s.regs.r14.toBitVec + 3640#64) .W32 (numW c.num) :=
    MemRd.of_pts32 (entails_trans hP (Entails.of_eq (by unfold NumCells; rw [sepConj_assoc])))
  simp only [List.cons_append, List.nil_append]
  xstep 4
  rw [hk]
  clear hk hrd
  generalize keyP e (65534 - l) c.num = K at h ⊢
  obtain ⟨j, hj, he⟩ := place_reg K
  have h := h j hj
  xstep 3
  rw [he]
  exact wpS_ncmp (S := s.regs.r14.toBitVec) (c := c) (j := j) (F := F) rfl hok.len hj rfl hw hP h

end ConLecheX86.F2.Prove.F11.Rfv.GoM
