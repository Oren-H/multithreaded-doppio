import ConLecheX86.Prove.Nat.DivmodCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

variable [XHost]

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, hb1, haq, hbr, hq53, hr53, hca,
    hcb⟩, ⟨hra, hrb, hwq, hwr⟩⟩ := hpre
  have hF : Facts x := ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx]; exact toNat_ofNat_lt (by omega)
  simp only [natDivC_eq] at hmem
  rw [natDivC_pre]
  xrun hk
  ·
    rename_i hge h1
    have hge' := ult_false hge
    have hlb : x.b.length = 1 := by
      have := congrArg BitVec.toNat h1; rw [hcn] at this; simpa using this
    have hb0 : (0#64 : BitVec 64).toNat < x.b.length := by simp; omega
    rw [← hdx, ConLecheX86.WordArrays.wordsRO_splitB _ 0#64 x.b hb0]
    xrun hk
    xcut .wLoop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hdi, hsi, hr8, hr9, hlb, rfl, by omega, ?_⟩
      show (0#64 : BitVec 64).toNat = natOfWords (x.a.drop s.regs.rsi.toBitVec.toNat) % x.B
      rw [hsn, List.drop_of_length_le (Nat.le_refl _)]; simp
    · rw [← wordsRO_split0 _ x.b (by omega), hdx] at hm
      rw [hsn, Nat.sub_self]
      simp only [wordsOf, List.append_nil, List.take_append_drop]
      exact hm
    · omega
  ·
    rename_i hlt _
    have hlt' := ult_true hlt
    xcut .sLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hdi, hsi, hr9, by omega, by simp⟩
    · simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [hdi, hr9]
      exact hm
  ·
    rename_i hge hne _
    have hge' := ult_false hge
    have hne' : x.b.length ≠ 1 := by
      intro h; rw [← hcn] at h
      have : s.regs.rcx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp [this] at hne
    xcut .cLoop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, ⟨hdx, hsi, hr8, hr9, hcx, by omega, by omega⟩, hdi, ?_, ?_⟩
      · show s.regs.rsi.toBitVec - s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 x.mw
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_sub, hsn, hcn, BitVec.toNat_ofNat, BitVec.toNat_ofNat, DivArgs.mw]
        omega
      · show (0#64 : BitVec 64).toNat < x.mw
        rw [DivArgs.mw]; simp
    · simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hm
    · show 2 ^ 60 * (64 * x.a.length) + 2 ^ 58 + (2 ^ 54 - (0#64 : BitVec 64).toNat) < 2 ^ 200
      simp; omega

/-- Path S's result: the quotient 0, the remainder `a`. -/

theorem r_sLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .sLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hdi, hsi, hr9, hlt, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  xrun hk
  ·
    rename_i hlt'
    have hjl := ult_true hlt'
    rw [hsn] at hjl
    have hlen : s.regs.r10.toBitVec.toNat <
        (x.a.take s.regs.r10.toBitVec.toNat ++ x.r.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hWl : (x.a.take s.regs.r10.toBitVec.toNat).length = s.regs.r10.toBitVec.toNat := by
      rw [List.length_take]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hjl,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen,
      Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl]
    have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .sLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hdi, hsi, hr9, hlt, by rw [hi1]; omega⟩
    · rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hjl]
      have hlen' : s.regs.r10.toBitVec.toNat <
          (x.a.take (s.regs.r10.toBitVec.toNat + 1) ++ x.r.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen', take_succ_getD _ hjl,
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge _
    have hjl := ult_false hge
    rw [hsn] at hjl
    have hj' : s.regs.r10.toBitVec.toNat = x.a.length := by omega
    xend
    rw [hj', List.take_of_length_le (Nat.le_refl _), hdi, hr9, hsp] at hm
    refine dm_ret x.q (x.a ++ x.r.drop x.a.length) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept ?_ hm
    show DivResult x 0#64 s.regs.rsi.toBitVec _ _
    rw [hsi]
    exact result_small x hF hlt

theorem r_wLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .wLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hdi, hsi, hr8, hr9, hlb, hr10, hi, hrem⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  rw [← hdi, ← hr8]
  have hBd := B_one x hlb
  have hBpos : 0 < x.B := by
    have := natOfWords_ge_of_canonical x.b hcb (by intro h; rw [h] at hlb; simp at hlb)
    rw [hlb] at this; show 0 < natOfWords x.b; simp at this; omega
  xrun hk
  ·
    rename_i _ hnz
    have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
    have hpos : 0 < s.regs.rcx.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rcx.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hne
      · exact h
    have hj : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hja : (s.regs.rcx.toBitVec - 1#64).toNat < x.a.length := by omega
    have hjq : (s.regs.rcx.toBitVec - 1#64).toNat < x.q.length := by omega
    have hii : s.regs.rcx.toBitVec.toNat = (s.regs.rcx.toBitVec - 1#64).toNat + 1 := by omega
    have hPl : (x.q.take (s.regs.rcx.toBitVec - 1#64).toNat).length = (s.regs.rcx.toBitVec - 1#64).toNat := by
      rw [List.length_take]; omega
    rw [hii, take_succ_append _ _ _ hjq]
    have hlenL : (s.regs.rcx.toBitVec - 1#64).toNat < (x.q.take (s.regs.rcx.toBitVec - 1#64).toNat ++
        (x.q.getD (s.regs.rcx.toBitVec - 1#64).toNat 0#64 ::
          (wordsOf (x.a.length - ((s.regs.rcx.toBitVec - 1#64).toNat + 1))
            (natOfWords (x.a.drop ((s.regs.rcx.toBitVec - 1#64).toNat + 1)) / x.B) ++ x.q.drop x.a.length))).length := by
      simp only [List.length_append, List.length_cons]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rcx.toBitVec - 1#64) x.a hja,
      ConLecheX86.WordArrays.words_splitB _ (s.regs.rcx.toBitVec - 1#64) _ hlenL,
      mid_take' _ _ _ hPl, mid_getD' _ _ _ hPl, mid_drop' _ _ _ hPl]
    xstep 1
    refine X86WP.wpS_divq rfl rfl rfl X86WP.RdM.reg64 ?_ ?_ X86WP.WrM.reg64 X86WP.WrM.reg64 ?_
    · simp only [X86WP.get64_r10]
      rw [hr10]; intro h; have h' := hBpos; rw [hBd, h] at h'; simp at h'
    · have key : s.regs.rdx.toBitVec.toNat < s.regs.r10.toBitVec.toNat := by
        rw [hr10, ← hBd, hrem]; exact Nat.mod_lt _ hBpos
      simp only [X86WP.get_low64, X86WP.get64_rdx, X86WP.get64_rax, X86WP.get64_r10]
      rw [Nat.mul_comm (2 ^ 64)]
      exact divw_digit_lt _ key
    intro st
    xrun hk
    rw [hii] at hrem hi
    xcut .wLoop
    case meas =>
      show 2 ^ 54 + (s.regs.rcx.toBitVec - 1#64).toNat < 2 ^ 54 + ((s.regs.rcx.toBitVec - 1#64).toNat + 1)
      omega
    case pre =>
      refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hdi, hsi, hr8, hr9, hlb, hr10, by omega, ?_⟩
      have hBlt : x.B < 2 ^ 64 := by rw [hBd]; exact (x.b.getD 0 0#64).isLt
      rw [BitVec.toNat_ofNat, hr10, ← hBd, hrem, divw_rem x.a (d := x.B) hja,
        Nat.mul_comm 18446744073709551616, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hBpos) hBlt)
    case mem =>
      have hdig : BitVec.ofNat 64 ((18446744073709551616 * s.regs.rdx.toBitVec.toNat +
              (x.a.getD (s.regs.rcx.toBitVec - 1#64).toNat 0#64).toNat) / s.regs.r10.toBitVec.toNat) =
          BitVec.ofNat 64 ((natOfWords (x.a.drop ((s.regs.rcx.toBitVec - 1#64).toNat + 1)) % x.B * 2 ^ 64 +
              (x.a.getD (s.regs.rcx.toBitVec - 1#64).toNat 0#64).toNat) / x.B) := by
        rw [hr10, ← hBd, hrem, Nat.mul_comm 18446744073709551616,
          show (18446744073709551616 : Nat) = 2 ^ 64 from rfl]
      rw [hdig, hdi, hr8] at hm
      have hlenG : (s.regs.rcx.toBitVec - 1#64).toNat < (x.q.take (s.regs.rcx.toBitVec - 1#64).toNat ++
          wordsOf (x.a.length - (s.regs.rcx.toBitVec - 1#64).toNat)
            (natOfWords (x.a.drop (s.regs.rcx.toBitVec - 1#64).toNat) / x.B) ++ x.q.drop x.a.length).length := by
        simp only [List.length_append, wordsOf_length, List.length_take, List.length_drop]; omega
      rw [ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rcx.toBitVec - 1#64) x.a hja,
        ConLecheX86.WordArrays.words_splitB _ (s.regs.rcx.toBitVec - 1#64) _ hlenG,
        divw_step x.a hBpos hja, List.append_assoc, List.cons_append,
        mid_take' _ _ _ hPl, mid_getD' _ _ _ hPl, mid_drop' _ _ _ hPl]
      xsep hm
  ·
    rename_i _ hz
    have hc0 : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
    rw [hc0] at hrem
    obtain ⟨w0, rt, hr⟩ : ∃ w0 rt, x.r = w0 :: rt := by
      cases h : x.r with
      | nil => rw [h] at hbr; simp at hbr
      | cons w rt => exact ⟨w, rt, rfl⟩
    rw [← hr9, hr, X86WP.Heap.pointsToWords64_cons]
    xrun hk
    rw [neg_sbb_neg]
    xcut (.stripQ (wordsOf x.a.length (x.A / x.B)) (s.regs.rdx.toBitVec :: rt))
    case pre =>
      obtain ⟨h1, h2, h3⟩ := rem_word s.regs.rdx.toBitVec rt
      refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hr8, wordsOf_length _ _, divw_end x.a hBpos,
        by rw [hr]; rfl, by rw [hlb]; exact h1, by rw [h2, hrem, List.drop_zero], h3, by rw [hlb, hr]; rfl,
        Nat.le_of_eq hsn, ?_⟩
      intro i hi1 hi2; rw [hsn] at hi1; omega
    case mem =>
      rw [hc0, List.take_zero, List.nil_append, Nat.sub_zero, List.drop_zero, hdi, hr8, hr9] at hm
      simp only [qbuf, X86WP.Heap.pointsToWords64_cons]
      xsep hm
    case meas =>
      show s.regs.rsi.toBitVec.toNat + 1 < 2 ^ 54 + s.regs.rcx.toBitVec.toNat
      rw [hsn, hc0]; omega

end ConLecheX86.Prove.Nat.Divmod
