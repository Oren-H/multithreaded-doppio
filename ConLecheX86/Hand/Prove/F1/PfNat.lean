import ConLecheX86Text.Version9
import ConLecheX86.Prove.F1.PfNatB1Run

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Hand.Prove.F1.PfNat

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (Cut Frame LongRegs NoDigitRegs TestRegs dist entry_n NatRes
  isD_ne_lf isD_ne_minus isDigit_of not_isDigit_of parse_pos parse_negzero val_lt val_succ first_nd digits_le_lf
  isD_of_ult not_isD_of_ult digit_val step_val)
open ConLecheX86.Prove.F1.PfNat (pfNatC NilRes nilAddr pf_end pf_ret low8_eq_minus_iff)
open ConLecheX86.Prove.F1.PfNatB1 hiding b3 code r_entry r_lead0 r_nodig r_eight r_test
  pfNat_meets_code

def b3 : Program := ⸨prog|
pf_nat__long:
  testb %al, %al
  je cl_reject
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe pf_nat__body
  retq⸩

def code : Program := PfNatB1.b0 ++ PfNatB1.b1 ++ PfNatB1.b2 ++ b3 ++ PfNatB1.b4 ++ PfNatB1.b5 ++ PfNatB1.b6

/-- The hand-written blocks are the reader's reading of `pf_nat.s` in the text set. -/
theorem code_eq_text : code = ConLecheX86.Text.Version9.fn.pf_nat := by rfl

variable [XHost]

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (PfNatB1.cuts x R ra t).Region (pfNatC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hinv⟩, hrL, hrS, hk6⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ x.L.length := by omega
  have r0 := rd_at (Q := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ pfNatC.pre x t.noMem ∗ R)
    (addr := s.regs.rdi.toBitVec) 0 .W64 (by simp only [pfNatC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; simp)
  have hrd0 : X86WP.RdOK s.regs.rdi.toBitVec 8 := X86WP.RdOK.within hrL (by rw [hdi]; simp; omega)
  have hret : X86WP.MemRd (SepProp.Satisfies (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ pfNatC.pre x t.noMem ∗ R))
      s.regs.rsp.toBitVec .W64 ra.toBitVec := by
    rw [hsp]; exact X86WP.Heap.MemRd.of_pts64 (by xent)
  xstep 9
  rw [← xw.eq_1, ← mk.eq_1]
  xstep 9
  ·
    rename_i hmz
    xcut .eight
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, rfl, (mk_eq_zero_iff h8).1 hmz⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    have hn0 : n = 0 := (pos_zero (pos_bswap_mk h8 hn hd hnd)).1 h7
    subst hn0
    xcut .nodig
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, rfl, hnd⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7 _ hz
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    xcut .lead0
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, (low8_eq_zero_iff h8).1 hz, n, hn, hn1, hd, hnd,
        zero32 hp hn⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7 _ hz _ _
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    have h0 : x.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [(low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    generalize BitVec.setWidth 32 (63#64 - (X86WP.bswap64 (mk x.L)).clz) ^^^ 63#32 = E at hp h7 ⊢
    rw [advance8 hp hn]
    xstep 3
    rw [shift_count8 hp hn1 hn]
    xstep 11
    rw [← fold.eq_1, fold_short h8 hn1 hn hd]
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := n) hn1 (by omega) hd hnd (Or.inl h0)
    have hlt : val x.L n < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xrun hk
    xend
    refine pf_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine ⟨Or.inl ⟨n, val x.L n, ?_, rfl, hlt, by omega, hnolf, hparse⟩, hk6⟩
    show s.regs.rdi.toBitVec + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 n
    rw [hdi]
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd

theorem r_lead0 {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (PfNatB1.cuts x R ra t).Region (pfNatC.Outcome 0 x R ra t) .lead0 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, hz, n, hn, h1, hd, hnd, hc⟩ := hpre
  have hret : X86WP.MemRd (SepProp.Satisfies (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R))
      s.regs.rsp.toBitVec .W64 ra.toBitVec := by
    rw [hsp]; exact X86WP.Heap.MemRd.of_pts64 (by xent)
  xrun hk
  ·
    xend
    exact pf_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i h15 _
    have hn1 : n = 1 := by
      have h := congrArg BitVec.toNat h15
      rw [hc] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    subst hn1
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 1) (Nat.le_refl 1) (by omega) hd hnd (Or.inr rfl)
    have hv : val x.L 1 = 0 := by
      have h := val_succ (L := x.L) (n := 0) (by omega)
      simp only [Nat.zero_add] at h
      rw [h, hz]
      simp [val, ConLeche.Json.digitsValue]
    rw [hv] at hparse
    xend
    refine pf_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine ⟨Or.inl ⟨1, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩, hk6⟩
    show s.regs.rdi.toBitVec + 1#64 = x.p + BitVec.ofNat 64 1
    rw [hdi]

theorem r_nodig {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (PfNatB1.cuts x R ra t).Region (pfNatC.Outcome 0 x R ra t) .nodig := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, hax, hnd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r2 := rd_at (Q := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R)
    (addr := s.regs.rdi.toBitVec + 2#64) 2 .W8 (by xent) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd2 : X86WP.RdOK (s.regs.rdi.toBitVec + 2#64) 1 := X86WP.RdOK.within hrL (by
    rw [hdi, show (2#64) = BitVec.ofNat 64 2 from rfl, off_toNat (by omega)]; omega)
  have hret : X86WP.MemRd (SepProp.Satisfies (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R))
      s.regs.rsp.toBitVec .W64 ra.toBitVec := by
    rw [hsp]; exact X86WP.Heap.MemRd.of_pts64 (by xent)
  xrun hk
  ·
    xend
    exact pf_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    xend
    exact pf_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i _ h29 hnd2 _
    obtain ⟨hm0, hz1⟩ := (low16_eq_iff h8).1 (by rw [← hax]; exact h29)
    have hnd' : ¬ IsD (x.L[2]'(by omega)) := not_isD_of_ult (by omega) hnd2
    obtain ⟨hnolf, hparse⟩ := parse_negzero (by omega) hm0 hz1 hnd'
    xend
    refine pf_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine ⟨Or.inl ⟨2, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩, hk6⟩
    show s.regs.rdi.toBitVec + 2#64 = x.p + BitVec.ofNat 64 2
    rw [hdi]
  ·
    rename_i hal _
    have hmin : x.L[0]'(by omega) ≠ 0x2D#8 := by
      intro hc
      have h := (low8_eq_minus_iff h8).2 hc
      rw [hax, h] at hal
      exact absurd hal (by decide)
    xend
    refine pf_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact ⟨Or.inr ⟨rfl, rfl, x.L[0]'(by omega), List.getElem?_eq_getElem (by omega), not_isDigit_of hnd, hmin⟩, hk6⟩

theorem r_eight {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (PfNatB1.cuts x R ra t).Region (pfNatC.Outcome 0 x R ra t) .eight := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < x.L.length := by
    rcases Nat.lt_or_ge e x.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have r0 := rd_at (Q := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R)
    (addr := s.regs.rdi.toBitVec + 8#64) 8 .W8 (by xent) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 1 := X86WP.RdOK.within hrL (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hret : X86WP.MemRd (SepProp.Satisfies (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R))
      s.regs.rsp.toBitVec .W64 ra.toBitVec := by
    rw [hsp]; exact X86WP.Heap.MemRd.of_pts64 (by xent)
  have hbig : fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val x.L 8) := by rw [hax]; exact fold_eight h8 hd
  xstep 3
  ·
    xend
    exact pf_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  xstep 11
  rw [← fold.eq_1, hbig]
  xrun hk
  ·
    rename_i hnd8
    have h0 : x.L[0]'(by omega) ≠ 0x30#8 := by
      intro hz
      have h1 := (low8_eq_zero_iff h8).2 hz
      rw [← hax] at h1
      have h2 := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
      rw [h1] at h2; exact absurd h2 (by decide)
    have hnd : ¬ IsD (x.L[8]'(by omega)) := not_isD_of_ult (by omega) hnd8
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd (Or.inl h0)
    have hlt : val x.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xend
    refine pf_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine ⟨Or.inl ⟨8, val x.L 8, ?_, rfl, hlt, by omega, hnolf, hparse⟩, hk6⟩
    show s.regs.rdi.toBitVec + 8#64 = x.p + BitVec.ofNat 64 8
    rw [hdi]
  ·
    rename_i hdig
    have h0 : x.L[0]'(by omega) ≠ 0x30#8 := by
      intro hz
      have h1 := (low8_eq_zero_iff h8).2 hz
      rw [← hax] at h1
      have h2 := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
      rw [h1] at h2; exact absurd h2 (by decide)
    have hdj : IsD (x.L[8]'(by omega)) := isD_of_ult (by omega) hdig
    have hd' : ∀ i (hi : i < 8 + 1), IsD (x.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i 8 with h | h
      · exact hd i h
      · have : i = 8 := by omega
        subst this; exact hdj
    have he'' : 8 + 1 ≤ e := digits_le_lf he (by omega) hd'
    xcut .test
    · dsimp only [TestRegs, Frame]
      refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, 8 + 1, by omega, by omega, ?_, hd', h0, ?_⟩
      · show s.regs.rdi.toBitVec + 9#64 = x.p + BitVec.ofNat 64 (8 + 1)
        rw [hdi]
      · rw [digit_val (by omega) hdj, step_val, val_succ (n := 8) (by omega)]
    · exact hm
    · show x.L.length - _ < 2 ^ 64
      omega

theorem r_test {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (PfNatB1.cuts x R ra t).Region (pfNatC.Outcome 0 x R ra t) .test := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, j, hj, h8j, hdx, hd, h0, hax⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r0 := rd_at (Q := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R)
    (addr := s.regs.rdx.toBitVec) j .W8 (by xent) (by simp only [Width.bytes]; omega) hdx
  have hdist : (s.regs.rdx.toBitVec - x.p).toNat = j := by rw [hdx]; exact off_toNat (by omega)
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrL (by rw [hdist]; omega)
  have hret : X86WP.MemRd (SepProp.Satisfies (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R))
      s.regs.rsp.toBitVec .W64 ra.toBitVec := by
    rw [hsp]; exact X86WP.Heap.MemRd.of_pts64 (by xent)
  have he' : j ≤ e := digits_le_lf he (by omega) hd
  xrun hk
  ·
    xend
    exact pf_end (Or.inl rfl) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i hnd19 hj19
    have hnd : ¬ IsD (x.L[j]) := not_isD_of_ult hj hnd19
    have hj19' : j ≤ 19 := by
      have hsub : (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec).toNat = j := by rw [hdi]; exact hdist
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hsub] at hj19
      exact hj19
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := j) (by omega) hj hd hnd (Or.inl h0)
    have hlt : val x.L j < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) hj19')
    xend
    refine pf_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact ⟨Or.inl ⟨j, val x.L j, hdx, hax, hlt, by omega, hnolf, hparse⟩, hk6⟩
  ·
    rename_i hdig
    have hdj : IsD (x.L[j]) := isD_of_ult hj hdig
    have hd' : ∀ i (hi : i < j + 1), IsD (x.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i j with h | h
      · exact hd i h
      · have : i = j := by omega
        subst this; exact hdj
    have he'' : j + 1 ≤ e := digits_le_lf he (by omega) hd'
    have hel : e < x.L.length := by
      rcases Nat.lt_or_ge e x.L.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
    have h1 : s.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (j + 1) := by
      rw [hdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    xcut .test
    · dsimp only [TestRegs, Frame]
      refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, j + 1, by omega, by omega, h1, hd', h0, ?_⟩
      rw [digit_val hj hdj, hax, step_val, val_succ hj]
    · exact hm
    · show x.L.length - (s.regs.rdx.toBitVec + 1#64 - x.p).toNat < x.L.length - (s.regs.rdx.toBitVec - x.p).toNat
      rw [h1, off_toNat (by omega), hdist]; omega

/-- **`pf_nat` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pfNat_meets_code {k : Nat} (hk : XInfixAt code k) :
    pfNatC.Meets 0 (Kraken.Labels.label! "pf_nat") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (PfNatB1.cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .lead0 => r_lead0 hk x R ra t | .nodig => r_nodig hk x R ra t
         | .eight => r_eight hk x R ra t | .test => r_test hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
    hmem

/-- **`pf_nat`, the text set.** The code the reader reads from `pf_nat.s` of the text set,
placed anywhere in any host program, meets `pfNatC`: for every cursor `p` and bytes `L` with the line invariant,
every caller's frame and return address, the call either returns with the System V registers kept, memory
unchanged, `rsi`, `rdi`, `r8`-`r11` kept, and `rdx = p + n`, `rax = v` where con-leche's `parseNumber` of the line
reads the natural number `v < 10^19` from its first `n` bytes, or `rdx = pf_nat__nil`, `rax = 0` when the byte at
`p` is neither a digit nor `-`; or it jumps to a give-up exit with the caller's frame unchanged. -/
theorem pf_nat_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.pf_nat k) :
    pfNatC.Meets 0 (Kraken.Labels.label! "pf_nat") :=
  pfNat_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.F1.PfNat
