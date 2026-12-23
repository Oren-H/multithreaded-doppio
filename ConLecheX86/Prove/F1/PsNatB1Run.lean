import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PsNatB1
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Prove.F1.Swar
import ConLecheX86.Prove.F1.PsNatVal
import ConLecheX86.Isa.Bits
import ConLecheX86.Prove.F1.SwarBsr

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PsNatB1

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar

variable [XHost]

open ConLecheX86.Prove.F1.PsNat (Cut Frame LongRegs NoDigitRegs TestRegs dist pn_end pn_ret entry_n psNatC NatRes
  parse_pos parse_negzero not_isD_of_ult isD_of_ult digits_le_lf digit_val step_val val_lt val_succ first_nd
  isD_ne_lf isD_ne_minus isDigit_of not_isDigit_of)

/-- At `ps_nat__zero` (form B1): the byte at `p` is `0`, the first non-digit is at `n`, `1 ≤ n < 8`, and
`ecx = 8n`. -/
def ZeroRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧ ∃ h8 : 8 ≤ x.L.length, x.L[0]'(by omega) = 0x30#8 ∧
    ∃ n, ∃ hn : n < 8, 1 ≤ n ∧ (∀ i (hi : i < n), IsD (x.L[i]'(by omega))) ∧ ¬ IsD (x.L[n]'(by omega)) ∧
      (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 8 * n

def cuts (x : LineArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ps_nat" | .lead0 => "ps_nat__zero" | .nodig => "ps_nat__nodigit"
    | .eight => "ps_nat__long" | .test => "ps_nat__test"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        psNatC.args x s ∧ psNatC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
        s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
    | .lead0 => fun s => ZeroRegs x t s
    | .nodig => fun s => NoDigitRegs x t s
    | .eight => fun s => LongRegs x t s
    | .test => fun s => TestRegs x t s
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (psNatC.pre x t.noMem ∗ R))
    | _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((x.p ↦ᵣ x.L) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .test => fun s => dist x s
    | _ => fun _ => 2 ^ 64

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (psNatC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hinv⟩, hrL, hrS, hk6⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ x.L.length := by omega
  have r0 := rd_at (Q := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ psNatC.pre x t.noMem ∗ R)
    (addr := s.regs.rdi.toBitVec) 0 .W64 (by simp only [psNatC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; simp)
  have hrd0 : X86WP.RdOK s.regs.rdi.toBitVec 8 := X86WP.RdOK.within hrL (by rw [hdi]; simp; omega)
  have hret : X86WP.MemRd (SepProp.Satisfies (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ psNatC.pre x t.noMem ∗ R))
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
    refine pn_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine ⟨⟨n, val x.L n, ?_, rfl, hlt, by omega, hnolf, hparse⟩, hk6⟩
    show s.regs.rdi.toBitVec + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 n
    rw [hdi]
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd

theorem r_lead0 {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (psNatC.Outcome 0 x R ra t) .lead0 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, hz, n, hn, h1, hd, hnd, hc⟩ := hpre
  have hret : X86WP.MemRd (SepProp.Satisfies (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.p ↦ᵣ x.L) ∗ R))
      s.regs.rsp.toBitVec .W64 ra.toBitVec := by
    rw [hsp]; exact X86WP.Heap.MemRd.of_pts64 (by xent)
  xrun hk
  ·
    xend
    exact pn_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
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
    refine pn_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine ⟨⟨1, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩, hk6⟩
    show s.regs.rdi.toBitVec + 1#64 = x.p + BitVec.ofNat 64 1
    rw [hdi]

theorem r_nodig {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (psNatC.Outcome 0 x R ra t) .nodig := by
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
    exact pn_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    xend
    exact pn_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i h29 hnd2 _
    obtain ⟨hm0, hz1⟩ := (low16_eq_iff h8).1 (by rw [← hax]; exact h29)
    have hnd' : ¬ IsD (x.L[2]'(by omega)) := not_isD_of_ult (by omega) hnd2
    obtain ⟨hnolf, hparse⟩ := parse_negzero (by omega) hm0 hz1 hnd'
    xend
    refine pn_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine ⟨⟨2, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩, hk6⟩
    show s.regs.rdi.toBitVec + 2#64 = x.p + BitVec.ofNat 64 2
    rw [hdi]

theorem r_eight {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (psNatC.Outcome 0 x R ra t) .eight := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < x.L.length := by
    rcases Nat.lt_or_ge e x.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  xrun hk
  ·
    xend
    exact pn_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · have h0 : x.L[0]'(by omega) ≠ 0x30#8 := by
      intro hz
      have h1 := (low8_eq_zero_iff h8).2 hz
      rw [← hax] at h1
      have h2 := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
      rw [h1] at h2; exact absurd h2 (by decide)
    have hbig : fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val x.L 8) := by rw [hax]; exact fold_eight h8 hd
    rw [← fold.eq_1, hbig]
    xcut .test
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, hk6⟩, 8, by omega, Nat.le_refl 8, ?_, hd, h0, rfl⟩
      show s.regs.rdi.toBitVec + 8#64 = x.p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
    · show x.L.length - _ < 2 ^ 64
      omega

theorem r_test {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (psNatC.Outcome 0 x R ra t) .test := by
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
    exact pn_end (Or.inl rfl) hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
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
    refine pn_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact ⟨⟨j, val x.L j, hdx, hax, hlt, by omega, hnolf, hparse⟩, hk6⟩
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

/-- **`ps_nat` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem psNat_meets_code {k : Nat} (hk : XInfixAt code k) :
    psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .lead0 => r_lead0 hk x R ra t | .nodig => r_nodig hk x R ra t
         | .eight => r_eight hk x R ra t | .test => r_test hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
    hmem

/-- **`ps_nat`, the pinned text (R5 form B1).** The code the reader reads from the pinned text of `ps_nat`
(`ConLecheX86Text/F1LeafB1`),
placed anywhere in any host program, meets `psNatC`: for every cursor `p` and bytes `L` with the line invariant,
every caller's frame and return address, the call either returns with the System V registers kept, memory
unchanged, `rsi`, `rdi`, `r8`-`r11` kept, and `rdx = p + n`, `rax = v` where con-leche's `parseNumber` of the line
reads the natural number `v < 10^19` from its first `n` bytes; or it jumps to a give-up exit with the caller's frame
unchanged. -/
theorem ps_nat_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.ps_nat k) :
    psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") :=
  psNat_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PsNatB1
