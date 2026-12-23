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
theorem out_getD' (W o : List (BitVec 64)) {i : Nat} (hW : W.length = i) :
    (W ++ o.drop i).getD i 0#64 = o.getD i 0#64 := by
  subst hW
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_drop, Nat.add_zero]

omit [XHost] in
theorem dbl_rbuf_getD (x : DivArgs) (R' : List (BitVec 64)) {i : Nat} (hR : R'.length = x.b.length + 1)
    (hi : i < x.b.length + 1) : (rbuf x R').getD i 0#64 = R'.getD i 0#64 := by
  unfold rbuf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

omit [XHost] in
theorem B_pos (x : DivArgs) (hcb : Canonical x.b) (hb1 : 1 ≤ x.b.length) : 0 < natOfWords x.b := by
  have := natOfWords_ge_of_canonical x.b hcb (by intro h; rw [h] at hb1; simp at hb1)
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) this

omit [XHost] in
/-- The doubled remainder with the bit brought in fits `lb + 1` words. -/
theorem dbl_fits (x : DivArgs) (R' : List (BitVec 64)) (β : Bool) {T : Nat} (hcb : Canonical x.b)
    (hb1 : 1 ≤ x.b.length) (hRv : natOfWords R' = rv x.A x.B T) :
    2 * natOfWords R' + β.toNat < 2 ^ (64 * (x.b.length + 1)) := by
  have hBpos := B_pos x hcb hb1
  have hlt := rv_lt (A := x.A) (T := T) hBpos
  have hBl := natOfWords_lt x.b
  have hβ : β.toNat ≤ 1 := Bool.toNat_le _
  have e : 2 ^ (64 * (x.b.length + 1)) = 2 ^ (64 * x.b.length) * 2 ^ 64 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
  rw [e, hRv]
  have h2 := Nat.mul_le_mul_left (2 ^ (64 * x.b.length)) (show (2 : Nat) ≤ 2 ^ 64 by decide)
  simp only [DivArgs.B] at hlt ⊢
  omega

omit [XHost] in
/-- The remainder buffer at the end of the doubling. -/
theorem dbl_buf (x : DivArgs) (R' : List (BitVec 64)) (β : Bool) (hR : R'.length = x.b.length + 1) :
    (dblLoop R' β (x.b.length + 1)).1 ++ (rbuf x R').drop (x.b.length + 1) =
      rbuf x (dblLoop R' β (x.b.length + 1)).1 := by
  unfold rbuf
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hR, Nat.sub_self, List.drop_zero]

theorem r_dbl {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (Q R' : List (BitVec 64)) (β : Bool) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) (.dbl Q R' β) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hRl, hQv, hRv, hβ, hj, hdi⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  obtain ⟨hdx, hsi, hr8, hr9, hr10, hlb2, hlba⟩ := id hL
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hlbn : s.regs.r10.toBitVec.toNat = x.b.length := by rw [hr10]; exact toNat_ofNat_lt (by omega)
  have hDl := dblLoop_length R' β s.regs.r11.toBitVec.toNat
  have hrbl : (rbuf x R').length = x.r.length := by
    simp only [rbuf, List.length_append, List.length_drop]; omega
  rw [← hr9]
  xrun hk
  ·
    rename_i hle
    have hjl : s.regs.r11.toBitVec.toNat ≤ x.b.length := by have := ult_false hle; omega
    have hlen : s.regs.r11.toBitVec.toNat < ((dblLoop R' β s.regs.r11.toBitVec.toNat).1 ++
        (rbuf x R').drop s.regs.r11.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, hDl, hrbl]; omega
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen, Pilot.out_take _ _ hDl,
      out_getD' _ _ hDl, Pilot.out_drop _ _ hDl, dbl_rbuf_getD x R' hRl (by omega)]
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hc : (s.regs.rdi.toBitVec != 0#64) = (dblLoop R' β s.regs.r11.toBitVec.toNat).2 := by
      rw [hdi, mask_ne]
    xrun hk
    rw [hc, sbb_self', adc_self_cf]
    xcut (.dbl Q R' β)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hRl, hQv, hRv, hβ, by rw [hi1]; omega, ?_⟩
      show mask _ = mask (dblLoop R' β (s.regs.r11.toBitVec + 1#64).toNat).2
      rw [hi1, dblLoop_succ_snd]
    · rw [hr9] at hm
      have hlen' : s.regs.r11.toBitVec.toNat < ((dblLoop R' β (s.regs.r11.toBitVec.toNat + 1)).1 ++
          (rbuf x R').drop (s.regs.r11.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_drop, dblLoop_length, hrbl]; omega
      rw [hi1, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', dblLoop_succ_fst,
        Pilot.new_take _ _ _ hDl, Pilot.new_getD _ _ _ hDl, Pilot.new_drop _ _ _ hDl]
      xsep hm
    · show _ + (2 ^ 54 - (s.regs.r11.toBitVec + 1#64).toNat) < _
      rw [hi1]; omega
  ·
    rename_i hgt
    have hjeq : s.regs.r11.toBitVec.toNat = x.b.length + 1 := by have := ult_true hgt; omega
    have hR2l := dblLoop_length R' β (x.b.length + 1)
    obtain ⟨_hR2c, hR2v⟩ := dblLoop_end R' β hRl (dbl_fits x R' β hcb hb1 hRv)
    have hR2 : natOfWords (dblLoop R' β (x.b.length + 1)).1 = r2 x.A x.B s.regs.rcx.toBitVec.toNat := by
      rw [hR2v, hRv, hβ, r2]
    rw [hjeq, dbl_buf x R' β hRl]
    have hlen : s.regs.r10.toBitVec.toNat < (rbuf x (dblLoop R' β (x.b.length + 1)).1).length := by
      simp only [rbuf, List.length_append, List.length_drop, hR2l]; omega
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen]
    xrun hk
    ·
      rename_i hz
      have htop : (dblLoop R' β (x.b.length + 1)).1.getD x.b.length 0#64 = 0#64 := by
        rw [dbl_rbuf_getD x _ hR2l (by omega), hlbn] at hz; exact hz
      xcut (.cmp Q (dblLoop R' β (x.b.length + 1)).1)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hR2l, hQv, hR2, ?_, ?_⟩
        · show s.regs.r10.toBitVec.toNat ≤ _; omega
        · show TopEq _ x.b s.regs.r10.toBitVec.toNat
          refine ⟨htop, fun i h1 h2 => ?_⟩
          omega
      · rw [← ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen, hr9] at hm
        xsep hm
      · show _ + s.regs.r10.toBitVec.toNat + 1 < _
        omega
    ·
      rename_i hne _ _
      have hne' : (rbuf x (dblLoop R' β (x.b.length + 1)).1).getD s.regs.r10.toBitVec.toNat 0#64 ≠ 0#64 := by
        simpa using hne
      have htop : (dblLoop R' β (x.b.length + 1)).1.getD x.b.length 0#64 ≠ 0#64 := by
        rw [dbl_rbuf_getD x _ hR2l (by omega), hlbn] at hne'; exact hne'
      have hgt := top_ne_gt hR2l htop
      xcut (.sub Q (dblLoop R' β (x.b.length + 1)).1)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hrc, hQl, hR2l, hQv, hR2, ?_, ?_, ?_⟩
        · rw [← hR2]; exact Nat.le_of_lt hgt
        · show (0#64 : BitVec 64).toNat ≤ _
          simp
        · show (0#64 : BitVec 64) = mask (subLoop _ x.b (0#64 : BitVec 64).toNat).2
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, subLoop, mask, Bool.false_eq_true, ↓reduceIte]
      · rw [← ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen, hr9] at hm
        simp only [subLoop, List.nil_append, List.drop_zero]
        xsep hm
      · show _ + (2 ^ 54 - (0#64 : BitVec 64).toNat) < _
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        omega

end ConLecheX86.Prove.Nat.Divmod
