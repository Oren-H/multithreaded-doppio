import ConLecheX86.Prove.Nat.DivmodCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

variable [XHost]

/-! ## Helpers of the subtraction region (names `sub_*`) -/

omit [XHost] in
/-- The cell at `j` of a buffer whose first `j` words were replaced. -/
theorem sub_cell_getD (W o : List (BitVec 64)) {j : Nat} (hW : W.length = j) :
    (W ++ o.drop j).getD j 0#64 = o.getD j 0#64 := by
  subst hW; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

omit [XHost] in
theorem sub_rbuf_getD (x : DivArgs) (R' : List (BitVec 64)) {j : Nat} (h : j < R'.length) :
    (rbuf x R').getD j 0#64 = R'.getD j 0#64 := by
  simp only [rbuf, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [XHost] in
theorem sub_rbuf_drop (x : DivArgs) (R' : List (BitVec 64)) (h : R'.length = x.b.length + 1) :
    (rbuf x R').drop (x.b.length + 1) = x.r.drop (x.b.length + 1) := by
  simp only [rbuf]; exact List.drop_left' h

omit [XHost] in
/-- The count of `shlq %cl`: `t % 64`. -/
theorem sub_cnt (v : BitVec 64) : (BitVec.extractLsb' 0 8 v).toNat &&& 63 = v.toNat % 64 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

omit [XHost] in
/-- `shrq $6`: the word index `t / 64`. -/
theorem sub_shr6 (v : BitVec 64) : (v >>> 6).toNat = v.toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
/-- A store into cell `j` (a machine word) folds back to `ws.set j v`. -/
theorem sub_words_setB (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat < ws.length) (v : BitVec 64) :
    (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ v) ∗ ((a + j * 8#64 + 8#64) ↦₆₄* ws.drop (j.toNat + 1)) =
      (a ↦₆₄* ws.set j.toNat v) := by
  have e : BitVec.ofNat 64 j.toNat = j := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := ConLecheX86.WordArrays.words_set a ws j.toNat hj v
  rw [e] at this; exact this

theorem r_sub {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (Q R' : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) (.sub Q R') := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, ⟨hdx, hsi, hr8, hr9, hr10, hlb2, hba⟩, hct, hQl, hRl, hQv, hRv,
    hBle, hj, hdi⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hr10n : s.regs.r10.toBitVec.toNat = x.b.length := by rw [hr10]; exact toNat_ofNat_lt (by omega)
  have hWl : (subLoop R' x.b s.regs.r11.toBitVec.toNat).1.length = s.regs.r11.toBitVec.toNat :=
    subLoop_length _ _ _
  have hc : (s.regs.rdi.toBitVec != 0#64) = (subLoop R' x.b s.regs.r11.toBitVec.toNat).2 := by
    rw [hdi, mask_ne]
  xrun hk
  ·
    rename_i hlt
    have hjl : s.regs.r11.toBitVec.toNat < x.b.length := by
      have := ult_true hlt; rw [hr10n] at this; exact this
    have hlen : s.regs.r11.toBitVec.toNat <
        ((subLoop R' x.b s.regs.r11.toBitVec.toNat).1 ++ (rbuf x R').drop s.regs.r11.toBitVec.toNat).length := by
      simp only [rbuf, List.length_append, List.length_drop, subLoop_length]; omega
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [← hdx, ← hr9, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.b hjl,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen,
      Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl, sub_cell_getD _ _ hWl, sub_rbuf_getD x R' (by omega)]
    xrun hk
    xcut (.sub Q R')
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, ⟨hdx, hsi, hr8, hr9, hr10, hlb2, hba⟩, hct, hQl, hRl, hQv, hRv,
        hBle, by rw [hi1]; omega, ?_⟩
      rw [sbb_self', sbb_cf, hi1, subLoop_succ_snd, hc]
    case mem =>
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.b hjl]
      have hlen' : s.regs.r11.toBitVec.toNat <
          ((subLoop R' x.b (s.regs.r11.toBitVec.toNat + 1)).1 ++
            (rbuf x R').drop (s.regs.r11.toBitVec.toNat + 1)).length := by
        simp only [rbuf, List.length_append, List.length_drop, subLoop_length]; omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', subLoop_succ_fst,
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      rw [hc, hdx, hr9] at hm
      xsep hm
    case meas =>
      rw [hi1]; omega
  ·
    rename_i hge
    have hjl : s.regs.r11.toBitVec.toNat = x.b.length := by
      have := ult_false hge; rw [hr10n] at this; omega
    have hlen : s.regs.r10.toBitVec.toNat <
        ((subLoop R' x.b s.regs.r11.toBitVec.toNat).1 ++ (rbuf x R').drop s.regs.r11.toBitVec.toNat).length := by
      simp only [rbuf, List.length_append, List.length_drop, subLoop_length]; omega
    rw [hjl] at hWl hc
    rw [← hr9, ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen, hr10n, hjl,
      Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl, sub_cell_getD _ _ hWl, sub_rbuf_getD x R' (by omega),
      sub_rbuf_drop x R' hRl]
    have hw : (s.regs.rcx.toBitVec >>> 6).toNat = s.regs.rcx.toBitVec.toNat / 64 := sub_shr6 _
    have hwl : (s.regs.rcx.toBitVec >>> 6).toNat < x.a.length := by rw [hw]; omega
    have hqlen : (s.regs.rcx.toBitVec >>> 6).toNat < (qbuf x Q).length := by
      simp only [qbuf, List.length_append, List.length_drop]; omega
    rw [← hr8, ConLecheX86.WordArrays.words_splitB _ (s.regs.rcx.toBitVec >>> 6) _ hqlen]
    have hk64 : s.regs.rcx.toBitVec.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have hBpos : 0 < x.B := by
      have := natOfWords_ge_of_canonical x.b hcb (by intro h; rw [h] at hb1; simp at hb1)
      exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) this
    obtain ⟨hqv, hrv⟩ := step_ge hBpos hBle
    xrun hk
    xcut (.bit (Q.set (s.regs.rcx.toBitVec >>> 6).toNat (Q.getD (s.regs.rcx.toBitVec >>> 6).toNat 0#64 |||
        1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)))
      ((subLoop R' x.b x.b.length).1 ++
        [R'.getD x.b.length 0#64 - BitVec.ofNat 64 (subLoop R' x.b x.b.length).2.toNat]))
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, ⟨hdx, hsi, hr8, hr9, hr10, hlb2, hba⟩, by omega,
        by rw [List.length_set]; exact hQl, by simp only [List.length_append, subLoop_length, List.length_singleton],
        ?_, ?_⟩
      · have htw : 64 * (s.regs.rcx.toBitVec.toNat / 64) + s.regs.rcx.toBitVec.toNat % 64 =
            s.regs.rcx.toBitVec.toNat := Nat.div_add_mod _ _
        have hbit : (Q.getD (s.regs.rcx.toBitVec >>> 6).toNat 0#64).getLsbD (s.regs.rcx.toBitVec.toNat % 64) =
            false := by
          rw [← testBit_natOfWords Q _ hk64, hw, htw, hQv, qc_testBit]
        have hv := or_bit _ hk64 hbit
        rw [sub_cnt]
        have hset := natOfWords_set Q (w := (s.regs.rcx.toBitVec >>> 6).toNat) (by omega)
          (Q.getD (s.regs.rcx.toBitVec >>> 6).toNat 0#64 ||| 1#64 <<< (s.regs.rcx.toBitVec.toNat % 64))
        have hP : 2 ^ (s.regs.rcx.toBitVec.toNat % 64) * 2 ^ (64 * (s.regs.rcx.toBitVec >>> 6).toNat) =
            2 ^ s.regs.rcx.toBitVec.toNat := by
          rw [← Nat.pow_add, hw]; congr 1; omega
        rw [hv, Nat.add_mul, hP] at hset
        omega
      · have hend := subLoop_end R' x.b rfl hRl (by rw [hRv]; exact hBle)
        rw [BitVec.sub_zero] at hend
        rw [hend, hRv]; exact hrv
    case mem =>
      have hqs : qbuf x (Q.set (s.regs.rcx.toBitVec >>> 6).toNat (Q.getD (s.regs.rcx.toBitVec >>> 6).toNat 0#64 |||
          1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63))) =
          (qbuf x Q).set (s.regs.rcx.toBitVec >>> 6).toNat (Q.getD (s.regs.rcx.toBitVec >>> 6).toNat 0#64 |||
            1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)) := by
        simp only [qbuf]; rw [List.set_append_left _ _ (by omega)]
      have hgq : (qbuf x Q).getD (s.regs.rcx.toBitVec >>> 6).toNat 0#64 =
          Q.getD (s.regs.rcx.toBitVec >>> 6).toNat 0#64 := by
        simp only [qbuf, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega : (s.regs.rcx.toBitVec >>> 6).toNat < Q.length)]
      have hlen3 : s.regs.r10.toBitVec.toNat < (rbuf x ((subLoop R' x.b x.b.length).1 ++
          [R'.getD x.b.length 0#64 - BitVec.ofNat 64 (subLoop R' x.b x.b.length).2.toNat])).length := by
        simp only [rbuf, List.length_append, List.length_drop, subLoop_length, List.length_singleton]; omega
      rw [hqs, ← sub_words_setB x.pq (s.regs.rcx.toBitVec >>> 6) _ hqlen,
        ConLecheX86.WordArrays.words_splitB x.pr s.regs.r10.toBitVec _ hlen3, hr10n]
      simp only [rbuf]
      rw [Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      rw [hgq, hc, hr8, hr9] at hm
      xsep hm
    case meas =>
      omega

end ConLecheX86.Prove.Nat.Divmod
