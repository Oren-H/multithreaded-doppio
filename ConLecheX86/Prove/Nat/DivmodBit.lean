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
/-- The count of `shlq %cl` with `rcx = v`: `v % 64`. -/
theorem bit_cnt (v : BitVec 64) : (BitVec.extractLsb' 0 8 v).toNat &&& 63 = v.toNat % 64 := shiftCount v

omit [XHost] in
/-- The word of `shrq $6`: `v / 64`. -/
theorem bit_wrd (v : BitVec 64) : (v >>> 6).toNat = v.toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
/-- A word inside `Q` read through the quotient buffer. -/
theorem bit_qbuf_getD (x : DivArgs) (Q : List (BitVec 64)) {w : Nat} (hw : w < Q.length) :
    (qbuf x Q).getD w 0#64 = Q.getD w 0#64 := by
  simp only [qbuf, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

omit [XHost] in
/-- A store inside `Q` through the quotient buffer. -/
theorem bit_qbuf_set (x : DivArgs) (Q : List (BitVec 64)) {w : Nat} (hw : w < Q.length) (v : BitVec 64) :
    qbuf x (Q.set w v) = (qbuf x Q).set w v := by
  simp only [qbuf]; rw [List.set_append_left w v hw]

omit [XHost] in
/-- After a store of `v` into cell `j`, a machine word: the split form folds back. -/
theorem bit_words_setB (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat < ws.length) (v : BitVec 64) :
    (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ v) ∗ ((a + j * 8#64 + 8#64) ↦₆₄* ws.drop (j.toNat + 1)) =
      (a ↦₆₄* ws.set j.toNat v) := by
  have e : BitVec.ofNat 64 j.toNat = j := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := ConLecheX86.WordArrays.words_set a ws j.toNat hj v
  rw [e] at this; exact this

omit [XHost] in
/-- Bit `t` of the quotient buffer is bit `t` of `a` (word `t / 64`, bit `t % 64`). -/
theorem bit_beta (Q : List (BitVec 64)) {A B t w K : Nat} (hQ : natOfWords Q = qv A B (t + 1))
    (hw : t / 64 = w) (hK : t % 64 = K) : (Q.getD w 0#64 &&& (1#64) <<< K != 0#64) = A.testBit t := by
  subst hw hK
  rw [and_bit_ne _ (Nat.mod_lt _ (by decide)), ← testBit_natOfWords Q (t / 64) (Nat.mod_lt _ (by decide)),
    Nat.div_add_mod, hQ, qv_testBit]

omit [XHost] in
/-- Bit `t` taken out of word `t / 64` of `Q` (`andq`, `xorq`): the value `qc`. -/
theorem bit_clear_val (Q : List (BitVec 64)) {A B t w K : Nat} (hQ : natOfWords Q = qv A B (t + 1))
    (hwl : w < Q.length) (hw : t / 64 = w) (hK : t % 64 = K) :
    natOfWords (Q.set w (Q.getD w 0#64 ^^^ (Q.getD w 0#64 &&& (1#64) <<< K))) = qc A B t := by
  have hb := bit_beta Q hQ hw hK
  subst hw hK
  have h1 := natOfWords_set Q hwl (Q.getD (t / 64) 0#64 ^^^ (Q.getD (t / 64) 0#64 &&& (1#64) <<< (t % 64)))
  have h2 := xor_and_bit (Q.getD (t / 64) 0#64) (k := t % 64) (Nat.mod_lt _ (by decide))
  rw [← and_bit_ne _ (Nat.mod_lt _ (by decide)), hb] at h2
  have h3 := qv_clear A B t
  have hp : 2 ^ t = 2 ^ (64 * (t / 64)) * 2 ^ (t % 64) := by rw [← Nat.pow_add, Nat.div_add_mod]
  rw [hQ, h3, ← h2, hp] at h1
  generalize natOfWords (Q.set (t / 64) _) = N at h1 ⊢
  generalize (Q.getD (t / 64) 0#64 ^^^ (Q.getD (t / 64) 0#64 &&& (1#64) <<< (t % 64))).toNat = v at h1
  generalize (A.testBit t).toNat = b at h1
  generalize 2 ^ (64 * (t / 64)) = P at h1
  generalize 2 ^ (t % 64) = S at h1
  generalize qc A B t = C at h1 ⊢
  have e1 : (v + b * S) * P = v * P + b * (P * S) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm S P]
  rw [e1] at h1
  omega

theorem r_bit {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (Q R' : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) (.bit Q R') := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, ⟨hdx, hsi, hr8, hr9, hr10, hlb2, hba⟩, hrc, hQl, hRl, hQv, hRv⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  xrun hk
  ·
    rename_i hnz _ _ _ _
    have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
    have hpos : 0 < s.regs.rcx.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rcx.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hne
      · exact h
    have ht : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hT : s.regs.rcx.toBitVec.toNat = (s.regs.rcx.toBitVec - 1#64).toNat + 1 := by omega
    have hw := bit_wrd (s.regs.rcx.toBitVec - 1#64)
    have hK := bit_cnt (s.regs.rcx.toBitVec - 1#64)
    have hwl : ((s.regs.rcx.toBitVec - 1#64) >>> 6).toNat < x.a.length := by rw [hw, ht]; omega
    have hwQl : ((s.regs.rcx.toBitVec - 1#64) >>> 6).toNat < Q.length := by omega
    have hlen : ((s.regs.rcx.toBitVec - 1#64) >>> 6).toNat < (qbuf x Q).length := by
      simp only [qbuf, List.length_append, List.length_drop]; omega
    rw [hT] at hQv hRv
    rw [← hr8, ConLecheX86.WordArrays.words_splitB _ ((s.regs.rcx.toBitVec - 1#64) >>> 6) (qbuf x Q) hlen]
    xrun hk
    rw [bit_qbuf_getD x Q hwQl]
    xcut (.dbl (Q.set ((s.regs.rcx.toBitVec - 1#64) >>> 6).toNat
        (Q.getD ((s.regs.rcx.toBitVec - 1#64) >>> 6).toNat 0#64 ^^^
          (Q.getD ((s.regs.rcx.toBitVec - 1#64) >>> 6).toNat 0#64 &&&
            (1#64) <<< ((BitVec.extractLsb' 0 8 (s.regs.rcx.toBitVec - 1#64)).toNat &&& 63))))
        R' (x.A.testBit (s.regs.rcx.toBitVec - 1#64).toNat))
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, ⟨hdx, hsi, hr8, hr9, hr10, hlb2, hba⟩, ?_, ?_, hRl,
        bit_clear_val Q hQv hwQl hw.symm hK.symm, hRv, rfl, ?_, ?_⟩
      · show (s.regs.rcx.toBitVec - 1#64).toNat < 64 * x.a.length
        omega
      · rw [List.length_set]; exact hQl
      · trivial
      · simp only [dblLoop.eq_1]
        rw [sbb_self', bit_beta Q hQv hw.symm hK.symm]
    case mem =>
      rw [hr8] at hm
      simp only [dblLoop.eq_1, List.nil_append, List.drop_zero]
      rw [bit_qbuf_set x Q hwQl, ← bit_words_setB x.pq ((s.regs.rcx.toBitVec - 1#64) >>> 6) (qbuf x Q) hlen]
      xsep hm
    case meas =>
      show 2 ^ 60 * (s.regs.rcx.toBitVec - 1#64).toNat + 2 ^ 55 + 3 * 2 ^ 54 +
          (2 ^ 54 - (0#64 : BitVec 64).toNat) < 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55
      rw [BitVec.toNat_zero]; omega
  ·
    rename_i _ hz
    have hc0 : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
    rw [hc0, qv_zero] at hQv
    rw [hc0, rv_zero] at hRv
    have hdx1 : (s.regs.r10.toBitVec + 1#64).toNat = x.b.length + 1 := by
      rw [hr10, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    xcut (.stripR Q R')
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hsi, hr8, hr9, hQl, hRl, hQv, hRv, ?_, ?_⟩
      · show (s.regs.r10.toBitVec + 1#64).toNat ≤ x.b.length + 1
        omega
      · intro i hi1 hi2
        have : (s.regs.r10.toBitVec + 1#64).toNat ≤ i := hi1
        omega
    case mem => xsep hm
    case meas =>
      show 2 ^ 54 + (s.regs.r10.toBitVec + 1#64).toNat < 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55
      rw [hdx1, hc0]; omega

end ConLecheX86.Prove.Nat.Divmod
