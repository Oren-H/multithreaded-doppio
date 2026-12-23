import ConLecheX86.Prove.Nat.DivmodCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

variable [XHost]

omit [XHost] in
/-- A word of the remainder buffer below `lb + 1` is a word of `R'`. -/
theorem rbuf_getD (x : DivArgs) (R' : List (BitVec 64)) {j : Nat} (h : j < R'.length) :
    (rbuf x R').getD j 0#64 = R'.getD j 0#64 := by
  simp only [rbuf, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [XHost] in
/-- The borrow chain before its first word: no words, no borrow. -/
theorem subLoop_zero (A B : List (BitVec 64)) : subLoop A B 0 = ([], false) := subLoop.eq_1 A B

omit [XHost] in
/-- The buffer at the head of the subtraction loop (`r11 = 0`): the remainder buffer itself. -/
theorem sub_head_buf (x : DivArgs) (R' : List (BitVec 64)) :
    (subLoop R' x.b 0).1 ++ (rbuf x R').drop 0 = rbuf x R' := by
  rw [subLoop_zero, List.drop_zero]; rfl

omit [XHost] in
/-- The carry register at the head of the subtraction loop (`r11 = 0`): no borrow. -/
theorem sub_head_mask (x : DivArgs) (R' : List (BitVec 64)) :
    (0#64 : BitVec 64) = mask (subLoop R' x.b 0).2 := by
  rw [subLoop_zero]; rfl

theorem r_cmp {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (Q R' : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) (.cmp Q R') := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hRl, hQv, hRv, hj, htop⟩ := hpre
  obtain ⟨hdx, hsi, hr8, hr9, hr10, hb2, hba⟩ := id hL
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  rw [← hdx, ← hr9]
  xrun hk
  ·
    rename_i _ hnz
    have hne : s.regs.r11.toBitVec ≠ 0#64 := by simpa using hnz
    have hpos : 0 < s.regs.r11.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.r11.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hne
      · exact h
    have hjn : (s.regs.r11.toBitVec - 1#64).toNat = s.regs.r11.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hjb : (s.regs.r11.toBitVec - 1#64).toNat < x.b.length := by omega
    have hjr : (s.regs.r11.toBitVec - 1#64).toNat < (rbuf x R').length := by
      simp only [rbuf, List.length_append, List.length_drop]; omega
    have hjR : (s.regs.r11.toBitVec - 1#64).toNat < R'.length := by omega
    have hii : s.regs.r11.toBitVec.toNat = (s.regs.r11.toBitVec - 1#64).toNat + 1 := by omega
    rw [hii] at htop
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.r11.toBitVec - 1#64) x.b hjb,
      ConLecheX86.WordArrays.words_splitB _ (s.regs.r11.toBitVec - 1#64) (rbuf x R') hjr]
    xrun hk
    ·
      rename_i hnlt hngt
      have heq : R'.getD (s.regs.r11.toBitVec - 1#64).toNat 0#64 =
          x.b.getD (s.regs.r11.toBitVec - 1#64).toNat 0#64 := by
        have h1 := ult_false hnlt; have h2 := ult_false hngt
        rw [rbuf_getD x R' hjR] at h1 h2
        exact BitVec.eq_of_toNat_eq (by omega)
      xcut (.cmp Q R')
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hRl, hQv, hRv,
          show (s.regs.r11.toBitVec - 1#64).toNat ≤ x.b.length by omega, topEq_step htop heq⟩
      · rw [← ConLecheX86.WordArrays.wordsRO_splitB _ _ x.b hjb,
          ← ConLecheX86.WordArrays.words_splitB _ _ (rbuf x R') hjr, hdx, hr9] at hm
        exact hm
      · show 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + 2 * 2 ^ 54 + (s.regs.r11.toBitVec - 1#64).toNat + 1 <
          2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + 2 * 2 ^ 54 + s.regs.r11.toBitVec.toNat + 1
        omega
    ·
      rename_i hlt
      have hlt' := ult_true hlt
      rw [rbuf_getD x R' hjR] at hlt'
      have hRB : natOfWords R' < natOfWords x.b := topEq_lt hRl hjb htop hlt'
      have hr2 : r2 x.A x.B s.regs.rcx.toBitVec.toNat < x.B := by rw [← hRv]; exact hRB
      obtain ⟨hq, hr⟩ := step_lt hr2
      xcut (.bit Q R')
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, Nat.le_of_lt hrc, hQl, hRl, hQv.trans hq, hRv.trans hr⟩
      · rw [← ConLecheX86.WordArrays.wordsRO_splitB _ _ x.b hjb,
          ← ConLecheX86.WordArrays.words_splitB _ _ (rbuf x R') hjr, hdx, hr9] at hm
        exact hm
      · show 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 <
          2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + 2 * 2 ^ 54 + s.regs.r11.toBitVec.toNat + 1
        omega
    ·
      rename_i _ hgt _ _
      have hgt' := ult_true hgt
      rw [rbuf_getD x R' hjR] at hgt'
      have hBR : natOfWords x.b < natOfWords R' := topEq_gt hRl hjb htop hgt'
      xcut (.sub Q R')
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hRl, hQv, hRv,
          by rw [← hRv]; exact Nat.le_of_lt hBR, by simp, sub_head_mask x R'⟩
      · rw [← ConLecheX86.WordArrays.wordsRO_splitB _ _ x.b hjb,
          ← ConLecheX86.WordArrays.words_splitB _ _ (rbuf x R') hjr, hdx, hr9] at hm
        rw [sub_head_buf x R']
        exact hm
      · show 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + (2 ^ 54 - (0#64 : BitVec 64).toNat) <
          2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + 2 * 2 ^ 54 + s.regs.r11.toBitVec.toNat + 1
        simp only [BitVec.toNat_zero]
        omega
  ·
    rename_i hz _ _
    have h0 : s.regs.r11.toBitVec.toNat = 0 := by rw [hz]; rfl
    rw [h0] at htop
    have hRB : natOfWords R' = natOfWords x.b := topEq_zero hRl htop
    xcut (.sub Q R')
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hRl, hQv, hRv,
        by rw [← hRv]; exact Nat.le_of_eq hRB.symm, by simp, sub_head_mask x R'⟩
    · rw [hdx, hr9] at hm
      rw [sub_head_buf x R']
      exact hm
    · show 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + (2 ^ 54 - (0#64 : BitVec 64).toNat) <
        2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + 2 * 2 ^ 54 + s.regs.r11.toBitVec.toNat + 1
      simp only [BitVec.toNat_zero]
      omega

end ConLecheX86.Prove.Nat.Divmod
