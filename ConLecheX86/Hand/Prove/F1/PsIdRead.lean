import ConLecheX86.Hand.Prove.F1.PsIdCode
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Prove.F1.Swar
import ConLecheX86.Prove.F1.PsNatVal
import ConLecheX86.Prove.F1.SwarBsr
import ConLecheX86.Isa.Bits
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Hand.Prove.F1.PsId

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PsNat (entry_n parse_pos parse_negzero not_isD_of_ult isD_of_ult digits_le_lf digit_val step_val val_lt val_succ first_nd)

variable [XHost]

/-- What every point keeps: the stack pointer, the registers that `ps_id` keeps, the line. -/
def Frame (x : LineArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧ X86WP.RdOK x.p x.L.length ∧
    s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- **The number read**: `rdx` behind its `n` bytes, `rax` its value modulo `2^64`, con-leche reads it from the line. -/
structure Num (x : LineArgs) (t s : MachineData) (n v : Nat) : Prop where
  frame : Frame x t s
  rdx : s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 n
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 v
  le : n ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take n
  parse : ConLeche.Json.parseNumber (line x.L) = some ((v : Int), (line x.L).drop n)

/-- The first `n` bytes are digits, the first of them no `0`. -/
def Digits (x : LineArgs) (n : Nat) : Prop := ∃ h : n < x.L.length, (∀ i (hi : i < n), IsD (x.L[i]'(by omega))) ∧ x.L[0]'(by omega) ≠ 0x30#8

/-- The memory: the line, the rest. -/
def Mem (x : LineArgs) (G : SepProp) : SepProp := (x.p ↦ᵣ x.L) ∗ G

/-- What stands behind the reading. -/
structure Behind (x : LineArgs) (t : MachineData) (G : SepProp) (T : MachineState → Prop) : Prop where
  short : ∀ n v s m, Num x t s n v → n ≤ 19 → v < 10 ^ 19 → m ⊨ Mem x G → Runs (Kraken.Labels.label! "ps_id__val") { s with dmem := m } T
  long : ∀ n s m, Num x t s n (val x.L n) → 19 < n → Digits x n → m ⊨ Mem x G → Runs (Kraken.Labels.label! "ps_id__long") { s with dmem := m } T
  give : ∀ a (s : MachineData), ConLecheX86.Prove.Exit.GiveUp a → s.regs.r14 = t.regs.r14 → s.regs.r15 = t.regs.r15 → s.df = false → Kept t s → s.dmem ⊨ Mem x G → T ⟨s, a⟩

inductive RCut | entry | lead0 | nodig | eight | test

/-- At `ps_id__rd_zero`: the byte at `p` is `0`, the first non-digit is at `n`, `1 ≤ n < 8`, and `ecx = 8n`. -/
def ZeroRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧ ∃ h8 : 8 ≤ x.L.length, x.L[0]'(by omega) = 0x30#8 ∧
    ∃ n, ∃ hn : n < 8, 1 ≤ n ∧ (∀ i (hi : i < n), IsD (x.L[i]'(by omega))) ∧ ¬ IsD (x.L[n]'(by omega)) ∧
      (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 8 * n

/-- At `ps_id__rd_long`: the first 8 bytes are digits, `rax` is their word xor `0x30..30`. -/
def LongRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧ ∃ h8 : 8 ≤ x.L.length, s.regs.rax.toBitVec = xw x.L ∧ ∀ i (hi : i < 8), IsD (x.L[i]'(by omega))

/-- At `ps_id__rd_nodigit`: the byte at `p` is not a digit. -/
def NoDigitRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧ ∃ h8 : 8 ≤ x.L.length, s.regs.rax.toBitVec = xw x.L ∧ ¬ IsD (x.L[0]'(by omega))

/-- At `ps_id__rd_test`: `rdx = p + j` with `j ≥ 8`, the first `j` bytes digits, the first not `0`, `rax` their value modulo `2^64`. -/
def TestRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧
    ∃ j, ∃ _ : j < x.L.length, 8 ≤ j ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 j ∧
      (∀ i (hi : i < j), IsD (x.L[i]'(by omega))) ∧ x.L[0]'(by omega) ≠ 0x30#8 ∧
      s.regs.rax.toBitVec = BitVec.ofNat 64 (val x.L j)

/-- The loop's measure: the bytes of `L` from `rdx` on. -/
def dist (x : LineArgs) (s : MachineData) : Nat := x.L.length - (s.regs.rdx.toBitVec - x.p).toNat

def rcuts (x : LineArgs) (G : SepProp) (t : MachineData) : Cuts RCut where
  lab
    | .entry => "ps_id" | .lead0 => "ps_id__rd_zero" | .nodig => "ps_id__rd_nodigit"
    | .eight => "ps_id__rd_long" | .test => "ps_id__rd_test"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧ X86WP.RdOK x.p x.L.length
    | .lead0 => ZeroRegs x t
    | .nodig => NoDigitRegs x t
    | .eight => LongRegs x t
    | .test => TestRegs x t
  mem
    | .entry => fun _ => SepProp.Satisfies (Mem x G)
    | _ => fun _ => SepProp.Satisfies (Mem x G)
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .test => fun s => dist x s
    | _ => fun _ => 2 ^ 64

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (G : SepProp)
    (t : MachineData) (T : MachineState → Prop) (hT : Behind x t G T) :
    (rcuts x G t).Region T .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hdi', hinv, hrL⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hdi : s.regs.rdi.toBitVec = x.p := by rw [hregs]; exact hdi'
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hk6 : s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 := by
    rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ x.L.length := by omega
  have r0 := rd_at (Q := Mem x G)
    (addr := s.regs.rdi.toBitVec) 0 .W64 (by simp only [Mem]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; simp)
  have hrd0 : X86WP.RdOK s.regs.rdi.toBitVec 8 := X86WP.RdOK.within hrL (by rw [hdi]; simp; omega)
  xstep 9
  rw [← xw.eq_1, ← mk.eq_1]
  xstep 9
  ·
    rename_i hmz
    xcut .eight
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, h8, rfl, (mk_eq_zero_iff h8).1 hmz⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    have hn0 : n = 0 := (pos_zero (pos_bswap_mk h8 hn hd hnd)).1 h7
    subst hn0
    xcut .nodig
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, h8, rfl, hnd⟩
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
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, h8, (low8_eq_zero_iff h8).1 hz, n, hn, hn1, hd, hnd,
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
    xrun hk stops ["ps_id__val", "ps_id__long"]
    refine exit_runs (fun m hm' => runs_trans (hT.short n (val x.L n) _ m ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, ?_, ?_, by omega, hnolf, hparse⟩ (by omega) hlt ?_) (fun st hst => Runs.done (Or.inl hst)))
    · show s.regs.rdi.toBitVec + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 n
      rw [hdi]
    · rfl
    · exact hm'
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd

theorem r_lead0 {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (G : SepProp)
    (t : MachineData) (T : MachineState → Prop) (hT : Behind x t G T) :
    (rcuts x G t).Region T .lead0 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, h8, hz, n, hn, h1, hd, hnd, hc⟩ := hpre
  xrun hk stops ["ps_id__val", "ps_id__long"]
  ·
    xend
    exact hT.give _ _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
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
    refine exit_runs (fun m hm' => runs_trans (hT.short 1 0 _ m ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, ?_, ?_, by omega, hnolf, hparse⟩ (by omega) (by decide) ?_) (fun st hst => Runs.done (Or.inl hst)))
    · show s.regs.rdi.toBitVec + 1#64 = x.p + BitVec.ofNat 64 1
      rw [hdi]
    · rfl
    · exact hm'

theorem r_nodig {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (G : SepProp)
    (t : MachineData) (T : MachineState → Prop) (hT : Behind x t G T) :
    (rcuts x G t).Region T .nodig := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, h8, hax, hnd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r2 := rd_at (Q := Mem x G)
    (addr := s.regs.rdi.toBitVec + 2#64) 2 .W8 (by simp only [Mem]; xent) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd2 : X86WP.RdOK (s.regs.rdi.toBitVec + 2#64) 1 := X86WP.RdOK.within hrL (by
    rw [hdi, show (2#64) = BitVec.ofNat 64 2 from rfl, off_toNat (by omega)]; omega)
  xrun hk stops ["ps_id__val", "ps_id__long"]
  ·
    xend
    exact hT.give _ _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend
    exact hT.give _ _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    rename_i h29 hnd2 _
    obtain ⟨hm0, hz1⟩ := (low16_eq_iff h8).1 (by rw [← hax]; exact h29)
    have hnd' : ¬ IsD (x.L[2]'(by omega)) := not_isD_of_ult (by omega) hnd2
    obtain ⟨hnolf, hparse⟩ := parse_negzero (by omega) hm0 hz1 hnd'
    refine exit_runs (fun m hm' => runs_trans (hT.short 2 0 _ m ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, ?_, ?_, by omega, hnolf, hparse⟩ (by omega) (by decide) ?_) (fun st hst => Runs.done (Or.inl hst)))
    · show s.regs.rdi.toBitVec + 2#64 = x.p + BitVec.ofNat 64 2
      rw [hdi]
    · rfl
    · exact hm'

theorem r_eight {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (G : SepProp)
    (t : MachineData) (T : MachineState → Prop) (hT : Behind x t G T) :
    (rcuts x G t).Region T .eight := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < x.L.length := by
    rcases Nat.lt_or_ge e x.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  xrun hk stops ["ps_id__val", "ps_id__long"]
  ·
    xend
    exact hT.give _ _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  · have h0 : x.L[0]'(by omega) ≠ 0x30#8 := by
      intro hz
      have h1 := (low8_eq_zero_iff h8).2 hz
      rw [← hax] at h1
      have h2 := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
      rw [h1] at h2; exact absurd h2 (by decide)
    have hbig : fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val x.L 8) := by rw [hax]; exact fold_eight h8 hd
    rw [← fold.eq_1, hbig]
    xcut .test
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, 8, by omega, Nat.le_refl 8, ?_, hd, h0, rfl⟩
      show s.regs.rdi.toBitVec + 8#64 = x.p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
    · show x.L.length - _ < 2 ^ 64
      omega

theorem r_test {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (G : SepProp)
    (t : MachineData) (T : MachineState → Prop) (hT : Behind x t G T) :
    (rcuts x G t).Region T .test := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, j, hj, h8j, hdx, hd, h0, hax⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r0 := rd_at (Q := Mem x G)
    (addr := s.regs.rdx.toBitVec) j .W8 (by simp only [Mem]; xent) (by simp only [Width.bytes]; omega) hdx
  have hdist : (s.regs.rdx.toBitVec - x.p).toNat = j := by rw [hdx]; exact off_toNat (by omega)
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrL (by rw [hdist]; omega)
  have he' : j ≤ e := digits_le_lf he (by omega) hd
  xrun hk stops ["ps_id__val", "ps_id__long"]
  ·
    rename_i hnd19 hj19
    have hnd : ¬ IsD (x.L[j]) := not_isD_of_ult hj hnd19
    have hj19' : 19 < j := by
      have hsub : (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec).toNat = j := by rw [hdi]; exact hdist
      simp only [BitVec.ult, decide_eq_true_eq, hsub] at hj19
      exact hj19
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := j) (by omega) hj hd hnd (Or.inl h0)
    exact exit_runs (fun m hm' => runs_trans (hT.long j _ m ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, hdx, hax, by omega, hnolf, hparse⟩ hj19' ⟨hj, hd, h0⟩ hm') (fun st hst => Runs.done (Or.inl hst)))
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
    exact exit_runs (fun m hm' => runs_trans (hT.short j (val x.L j) _ m ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, hdx, hax, by omega, hnolf, hparse⟩ hj19' hlt hm') (fun st hst => Runs.done (Or.inl hst)))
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
      refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hk6⟩, j + 1, by omega, by omega, h1, hd', h0, ?_⟩
      rw [digit_val hj hdj, hax, step_val, val_succ hj]
    · exact hm
    · show x.L.length - (s.regs.rdx.toBitVec + 1#64 - x.p).toNat < x.L.length - (s.regs.rdx.toBitVec - x.p).toNat
      rw [h1, off_toNat (by omega), hdist]; omega

/-- **The number is read**: from the entry to whatever stands behind `ps_id__val` and `ps_id__long`. -/
theorem read {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (G : SepProp) (t : MachineData) (T : MachineState → Prop) (hT : Behind x t G T)
    (hdf : t.df = false) (hdi : t.regs.rdi.toBitVec = x.p) (hinv : LineInv x.L) (hrL : X86WP.RdOK x.p x.L.length)
    (hm : t.dmem ⊨ Mem x G) : Runs (Kraken.Labels.label! "ps_id") t T :=
  (rcuts x G t).runs_label
    (fun | .entry => r_entry hk x G t T hT | .lead0 => r_lead0 hk x G t T hT | .nodig => r_nodig hk x G t T hT
         | .eight => r_eight hk x G t T hT | .test => r_test hk x G t T hT)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hdi, hinv, hrL⟩ hm

end ConLecheX86.Hand.Prove.F1.PsId
