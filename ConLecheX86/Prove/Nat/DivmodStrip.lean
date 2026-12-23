import ConLecheX86.Prove.Nat.DivmodCuts
import ConLecheX86.Prove.Nat.Cells

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

variable [XHost]

omit [XHost] in
theorem strip_getD_append (P S : List (BitVec 64)) {i : Nat} (h : i < P.length) :
    (P ++ S).getD i 0#64 = P.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [XHost] in
theorem strip_dec (j : BitVec 64) (hj : 1 ≤ j.toNat) : (j - 1#64).toNat = j.toNat - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem strip_pos {j : BitVec 64} (h : j ≠ 0#64) : 1 ≤ j.toNat := by
  have h0 : j.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  omega

/-! ## The arithmetic of the two exits -/

omit [XHost] in
theorem strip_B_pos (x : DivArgs) (hb1 : 1 ≤ x.b.length) (hcb : Canonical x.b) : 0 < x.B := by
  have h1 := natOfWords_ge_of_canonical x.b hcb (by intro h; rw [h] at hb1; simp at hb1)
  have h2 : 0 < 2 ^ (64 * (x.b.length - 1)) := Nat.two_pow_pos _
  show 0 < natOfWords x.b
  omega

omit [XHost] in
/-- The remainder `A % B < B < 2^(64 lb)` in `lb + 1` words: its top word is 0. -/
theorem strip_top_zero (x : DivArgs) (R' : List (BitVec 64)) (hRl : R'.length = x.b.length + 1)
    (hRv : natOfWords R' = x.A % x.B) (hB : 0 < x.B) : R'.getD x.b.length 0#64 = 0#64 := by
  have h1 := natOfWords_top R' hRl
  have h2 : x.A % x.B < x.B := Nat.mod_lt _ hB
  have h3 : natOfWords x.b < 2 ^ (64 * x.b.length) := natOfWords_lt x.b
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.zero_mod]
  rcases Nat.eq_zero_or_pos (R'.getD x.b.length 0#64).toNat with h | h
  · exact h
  · have h4 : 2 ^ (64 * x.b.length) ≤ 2 ^ (64 * x.b.length) * (R'.getD x.b.length 0#64).toNat :=
      Nat.le_mul_of_pos_right _ h
    have h5 : x.B = natOfWords x.b := rfl
    omega

omit [XHost] in
/-- The exit of the remainder's strip: the facts of the cut `stripQ` about the remainder buffer. -/
theorem strip_r_exit (x : DivArgs) (R' : List (BitVec 64)) (r : Nat) (hbr : x.b.length + 1 ≤ x.r.length)
    (hRl : R'.length = x.b.length + 1) (hRv : natOfWords R' = x.A % x.B) (hr : r ≤ x.b.length + 1)
    (hz : ∀ i, r ≤ i → i < x.b.length + 1 → R'.getD i 0#64 = 0#64)
    (htop : r = 0 ∨ R'.getD (r - 1) 0#64 ≠ 0#64) :
    (rbuf x R').length = x.r.length ∧
      natOfWords ((rbuf x R').take r) = x.A % x.B ∧ Canonical ((rbuf x R').take r) ∧
      (rbuf x R').drop (x.b.length + 1) = x.r.drop (x.b.length + 1) := by
  have ht : (rbuf x R').take r = R'.take r := List.take_append_of_le_length (by omega)
  obtain ⟨hv, hc⟩ := strip_exit R' hr (by omega) hz htop
  refine ⟨?_, ?_, ?_, List.drop_left' hRl⟩
  · simp only [rbuf, List.length_append, List.length_drop]; omega
  · rw [ht, hv, natOfWords_take_of_le R' (by omega), hRv]
  · rw [ht]; exact hc

omit [XHost] in
/-- The exit of the quotient's strip: the result relation of the contract. -/
theorem strip_result (x : DivArgs) (Q R' : List (BitVec 64)) (lq lr : BitVec 64) (haq : x.a.length ≤ x.q.length)
    (hQl : Q.length = x.a.length) (hQv : natOfWords Q = x.A / x.B) (hRl : R'.length = x.r.length)
    (hdx : lr.toNat ≤ x.b.length) (hRv : natOfWords (R'.take lr.toNat) = x.A % x.B)
    (hRc : Canonical (R'.take lr.toNat)) (hRd : R'.drop (x.b.length + 1) = x.r.drop (x.b.length + 1))
    (hax : lq.toNat ≤ x.a.length) (hz : ∀ i, lq.toNat ≤ i → i < x.a.length → Q.getD i 0#64 = 0#64)
    (htop : lq.toNat = 0 ∨ Q.getD (lq.toNat - 1) 0#64 ≠ 0#64) :
    DivResult x lq lr (qbuf x Q) R' := by
  have ht : (qbuf x Q).take lq.toNat = Q.take lq.toNat := List.take_append_of_le_length (by omega)
  obtain ⟨hv, hc⟩ := strip_exit Q hax (by omega) hz htop
  refine ⟨?_, hRl, hax, hdx, ?_, hRv, ?_, hRc, List.drop_left' hQl, hRd⟩
  · simp only [qbuf, List.length_append, List.length_drop]; omega
  · rw [ht, hv, natOfWords_take_of_le Q (by omega)]; exact hQv
  · rw [ht]; exact hc

/-! ## The regions -/

theorem r_stripR {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (Q R' : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) (.stripR Q R') := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hsi, hr8, hr9, hQl, hRl, hQv, hRv, hdx, hz⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hbl : (rbuf x R').length = x.r.length := by
    simp only [rbuf, List.length_append, List.length_drop]; omega
  have hB := strip_B_pos x hb1 hcb
  rw [← hr9]
  xrun hk
  ·
    rename_i hnz
    have hpos : 1 ≤ s.regs.rdx.toBitVec.toNat := strip_pos (by simpa using hnz)
    have hdec := strip_dec _ hpos
    have hlt : s.regs.rdx.toBitVec.toNat - 1 < R'.length := by omega
    have hg : (rbuf x R').getD (s.regs.rdx.toBitVec.toNat - 1) 0#64 =
        R'.getD (s.regs.rdx.toBitVec.toNat - 1) 0#64 := strip_getD_append _ _ hlt
    rw [ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r9.toBitVec s.regs.rdx.toBitVec (rbuf x R') hpos (by rw [hbl]; omega)]
    xrun hk
    ·
      rename_i h0
      xcut (.stripR Q R')
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hsi, hr8, hr9, hQl, hRl, hQv, hRv, by rw [hdec]; omega, ?_⟩
        rw [hdec]
        exact strip_step R' (by omega) hz (by rw [← hg]; exact h0)
      · rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r9.toBitVec s.regs.rdx.toBitVec (rbuf x R') hpos (by rw [hbl]; omega), hr9] at hm
        exact hm
      · rw [hdec]; omega
    ·
      rename_i hne
      have htop : R'.getD (s.regs.rdx.toBitVec.toNat - 1) 0#64 ≠ 0#64 := by rw [← hg]; simpa using hne
      have hle : s.regs.rdx.toBitVec.toNat ≤ x.b.length := by
        have htz := strip_top_zero x R' hRl hRv hB
        refine Nat.le_of_not_lt (fun hc => htop ?_)
        have e : s.regs.rdx.toBitVec.toNat - 1 = x.b.length := by omega
        rw [e]; exact htz
      obtain ⟨h1, h2, h3, h4⟩ := strip_r_exit x R' _ hbr hRl hRv hdx hz (Or.inr htop)
      xcut (.stripQ Q (rbuf x R'))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hr8, hQl, hQv, h1, hle, h2, h3, h4, ?_, ?_⟩
        · rw [hsi, toNat_ofNat_lt (by omega)]; exact Nat.le_refl _
        · intro i hi1 hi2; rw [hsi, toNat_ofNat_lt (by omega)] at hi1; omega
      · rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r9.toBitVec s.regs.rdx.toBitVec (rbuf x R') hpos (by rw [hbl]; omega), hr9] at hm
        exact hm
      · show s.regs.rsi.toBitVec.toNat + 1 < 2 ^ 54 + s.regs.rdx.toBitVec.toNat
        rw [hsi, toNat_ofNat_lt (by omega)]; omega
  ·
    rename_i h0
    have hr0 : s.regs.rdx.toBitVec.toNat = 0 := by rw [h0]; rfl
    obtain ⟨h1, h2, h3, h4⟩ := strip_r_exit x R' _ hbr hRl hRv hdx hz (Or.inl hr0)
    xcut (.stripQ Q (rbuf x R'))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hr8, hQl, hQv, h1, by omega, h2, h3, h4, ?_, ?_⟩
      · rw [hsi, toNat_ofNat_lt (by omega)]; exact Nat.le_refl _
      · intro i hi1 hi2; rw [hsi, toNat_ofNat_lt (by omega)] at hi1; omega
    · rw [hr9] at hm
      exact hm
    · show s.regs.rsi.toBitVec.toNat + 1 < 2 ^ 54 + s.regs.rdx.toBitVec.toNat
      rw [hsi, toNat_ofNat_lt (by omega)]; omega

theorem r_stripQ {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (Q R' : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) (.stripQ Q R') := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hr8, hQl, hQv, hRl, hdx, hRv, hRc, hRd, hax, hz⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hql : (qbuf x Q).length = x.q.length := by
    simp only [qbuf, List.length_append, List.length_drop]; omega
  rw [← hr8]
  xrun hk
  ·
    rename_i hnz
    have hpos : 1 ≤ s.regs.rax.toBitVec.toNat := strip_pos (by simpa using hnz)
    have hdec := strip_dec _ hpos
    have hlt : s.regs.rax.toBitVec.toNat - 1 < Q.length := by omega
    have hg : (qbuf x Q).getD (s.regs.rax.toBitVec.toNat - 1) 0#64 =
        Q.getD (s.regs.rax.toBitVec.toNat - 1) 0#64 := strip_getD_append _ _ hlt
    rw [ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r8.toBitVec s.regs.rax.toBitVec (qbuf x Q) hpos (by rw [hql]; omega)]
    xrun hk
    ·
      rename_i h0
      xcut (.stripQ Q R')
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hr8, hQl, hQv, hRl, hdx, hRv, hRc, hRd, by rw [hdec]; omega, ?_⟩
        rw [hdec]
        exact strip_step Q (by omega) hz (by rw [← hg]; exact h0)
      · rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r8.toBitVec s.regs.rax.toBitVec (qbuf x Q) hpos (by rw [hql]; omega), hr8] at hm
        exact hm
      · rw [hdec]; omega
    ·
      rename_i hne
      xend
      rw [← ConLecheX86.Prove.Nat.Cells.words_splitTop s.regs.r8.toBitVec s.regs.rax.toBitVec (qbuf x Q) hpos (by rw [hql]; omega), hr8, hsp] at hm
      refine dm_ret (qbuf x Q) R' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      exact strip_result x Q R' s.regs.rax.toBitVec s.regs.rdx.toBitVec haq hQl hQv hRl hdx hRv hRc hRd hax hz
        (Or.inr (by rw [← hg]; simpa using hne))
  ·
    rename_i h0
    xend
    rw [hr8, hsp] at hm
    refine dm_ret (qbuf x Q) R' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact strip_result x Q R' s.regs.rax.toBitVec s.regs.rdx.toBitVec haq hQl hQv hRl hdx hRv hRc hRd hax hz
      (Or.inl (by rw [h0]; rfl))

end ConLecheX86.Prove.Nat.Divmod
