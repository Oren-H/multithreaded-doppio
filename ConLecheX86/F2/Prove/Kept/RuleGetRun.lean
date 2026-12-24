import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RuleSpareImg

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Kept (DImg DCells DOK keyW ruleHash ruleRead RArgs ruleGetC slotOf_lt key_regs bv_of_nat rule_off rd_slot leaf_ret)
open ConLecheX86.Model.RuleSpare (next start next_lt start_lt)

namespace ConLecheX86.F2.Prove.Kept.Spare

def getB0 : Program := ⸨prog|
rule_get:
  movq %rdx, %rax
  shlq $32, %rax
  orq %rdi, %rax
  movabsq $11400714819323198485, %rcx
  movq %rax, %rdx
  imulq %rcx, %rdx
  xorq %rsi, %rdx
  imulq %rcx, %rdx
  movzbl 616(%r14), %ecx
  shrq %cl, %rdx
  andq 608(%r14), %rdx
  addq 904(%r14), %rdx
  cmpq (%rdx), %rax
  jne rule_get__spare
  cmpl %esi, 8(%rdx)
  jne rule_get__spare
  movl 12(%rdx), %eax
  retq⸩

def getB1 : Program := ⸨prog|
rule_get__spare:
  jmp rule_get_spare⸩

def getCode : Program := getB0 ++ getB1

def spareB0 : Program := ⸨prog|
rule_get_spare:
  subq 904(%r14), %rdx
  andl $524272, %edx
  movl $16, %r8d⸩

def spareB1 : Program := ⸨prog|
rule_get_spare__probe:
  movq 56098816(%r14,%rdx), %rcx
  testq %rcx, %rcx
  je rule_get_spare__miss
  cmpq %rax, %rcx
  jne rule_get_spare__next
  movq 56098824(%r14,%rdx), %rcx
  cmpl %esi, %ecx
  je rule_get_spare__found⸩

def spareB2 : Program := ⸨prog|
rule_get_spare__next:
  leaq 16(%rdx), %rcx
  andl $240, %ecx
  andq $-256, %rdx
  orq %rcx, %rdx
  subl $1, %r8d
  jne rule_get_spare__probe⸩

def spareB3 : Program := ⸨prog|
rule_get_spare__miss:
  xorl %eax, %eax
  retq⸩

def spareB4 : Program := ⸨prog|
rule_get_spare__found:
  movq %rcx, %rax
  shrq $32, %rax
  retq⸩

def getSpareCode : Program := spareB0 ++ spareB1 ++ spareB2 ++ spareB3 ++ spareB4

variable [XHost]

inductive GCut | entry | off | spare | probe (n p : Nat) | next (n p : Nat) | miss | found (w : BitVec 64)

def slot (x : RArgs) : Nat := x.tab.slotOf (ruleHash x.c x.cj x.us)

omit [XHost] in
theorem ruleRead_eq (x : RArgs) : ruleRead x.tab x.c x.cj x.us =
    if x.tab.w0 (slot x) = keyW x.c x.us ∧ (x.tab.w1 (slot x)).toNat % 2 ^ 32 = x.cj then (x.tab.w1 (slot x)).toNat / 2 ^ 32
    else spFind x.tab.spares (keyW x.c x.us) x.cj 16 (start (slot x)) := rfl

def GMid (x : RArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ (ruleGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8) ∧
    (x.c < 2 ^ 32 ∧ x.cj < 2 ^ 32 ∧ x.us < 2 ^ 32 ∧ DOK x.tab ∧ x.tab.spare.length = 65536) ∧ s.regs.rsi.toBitVec.toNat = x.cj

def gcuts (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab
    | .entry => "rule_get" | .off => "rule_get__spare" | .spare => "rule_get_spare" | .probe .. => "rule_get_spare__probe" | .next .. => "rule_get_spare__next" | .miss => "rule_get_spare__miss"
    | .found _ => "rule_get_spare__found"
  pre
    | .entry => fun s => GMid x t s ∧ s.regs.rdi.toBitVec.toNat = x.c ∧ s.regs.rdx.toBitVec.toNat = x.us
    | .off | .spare => fun s => GMid x t s ∧ s.regs.rax.toBitVec = keyW x.c x.us ∧ s.regs.rdx.toBitVec = x.tab.base + BitVec.ofNat 64 (16 * slot x) ∧
        ruleRead x.tab x.c x.cj x.us = spFind x.tab.spares (keyW x.c x.us) x.cj 16 (start (slot x))
    | .probe n p => fun s => GMid x t s ∧ s.regs.rax.toBitVec = keyW x.c x.us ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * p) ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 n ∧ p < 32768 ∧ 0 < n ∧ n ≤ 16 ∧
        ruleRead x.tab x.c x.cj x.us = spFind x.tab.spares (keyW x.c x.us) x.cj n p
    | .next n p => fun s => GMid x t s ∧ s.regs.rax.toBitVec = keyW x.c x.us ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * p) ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 n ∧ p < 32768 ∧ 0 < n ∧ n ≤ 16 ∧
        ruleRead x.tab x.c x.cj x.us = spFind x.tab.spares (keyW x.c x.us) x.cj (n - 1) (ConLecheX86.Model.RuleSpare.next p)
    | .miss => fun s => GMid x t s ∧ ruleRead x.tab x.c x.cj x.us = 0
    | .found w => fun s => GMid x t s ∧ s.regs.rcx.toBitVec = w ∧ ruleRead x.tab x.c x.cj x.us = w.toNat / 2 ^ 32
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ruleGetC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 101
    | .off => fun _ => 100
    | .spare => fun _ => 99
    | .probe n _ => fun _ => 2 * n + 1
    | .next n _ => fun _ => 2 * n
    | .miss | .found _ => fun _ => 0

theorem get_ret {x : RArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : st.regs.rax.toBitVec.toNat = ruleRead x.tab x.c x.cj x.us)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (ruleGetC.pre x t.noMem ∗ R)) :
    ruleGetC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  leaf_ret (P := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab) rfl hrsp hdf hsaved hkept hres (by rw [memRegion_zero, SepProp.emp_sepConj]; exact hm)

theorem g_miss {k : Nat} (hk : XInfixAt getSpareCode k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (gcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hacc, hok, hsi⟩, hz⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hrs := hacc.2
  xrun hk
  xend
  refine get_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by rw [hz]; rfl) ?_
  rw [hsp] at hm
  exact hm

theorem g_next {k : Nat} (hk : XInfixAt getSpareCode k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (n p : Nat) :
    (gcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) (.next n p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hacc, hok, hsi⟩, hax, hdx, h8, hp, h0, hn, hr⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xrun hk
  ·
    rename_i hz
    rw [h8] at hz
    have h1 : n ≠ 1 := fun e => by rw [(left_one hn).2 e] at hz; exact absurd hz (by decide)
    xcut (.probe (n - 1) (ConLecheX86.Model.RuleSpare.next p))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hacc, hok, hsi⟩, hax, ?_, ?_, next_lt hp, by lia, by lia, hr⟩
      · rw [hdx]; exact next_bv hp
      · rw [h8]; exact left_bv h0 hn
    · exact hm
    · show 2 * (n - 1) + 1 < 2 * n; lia
  ·
    rename_i hz
    rw [h8] at hz
    have h1 : n = 1 := (left_one hn).1 hz
    xcut .miss
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hacc, hok, hsi⟩, ?_⟩
      rw [hr, h1]; rfl
    · exact hm
    · show 0 < 2 * n; lia

omit [XHost] in
theorem get_open (S : BitVec 64) (x : RArgs) {p : Nat} (hs : x.tab.spare.length = 65536) (hp : p < 32768) :
    DCells S 904#64 608#64 616#64 x.tab = (((S + BitVec.ofNat 64 (16 * p) + 56098816#64) ↦₆₄ x.tab.spares.w0 p) ∗ ((S + BitVec.ofNat 64 (16 * p) + 56098824#64) ↦₆₄ x.tab.spares.w1 p) ∗
      SpRest S p x.tab.spares ∗ ((S + 904#64) ↦₆₄ x.tab.base) ∗ ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) ∗ ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - x.tab.lg)) ∗ (x.tab.base ↦₆₄* x.tab.ws)) := by
  have h := sp_words S (t := x.tab.spares) hs hp
  unfold SpCells at h
  unfold DCells
  rw [show x.tab.spare = x.tab.spares.ws from rfl, h]
  ac_rfl

theorem g_probe {k : Nat} (hk : XInfixAt getSpareCode k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (n p : Nat) :
    (gcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) (.probe n p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hacc, hok, hsi⟩, hax, hdx, h8, hp, h0, hn, hr⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨hR0, hR8⟩ := sp_ok hacc.1.2.2 hp
  have hrs := hacc.2
  have hbox : ruleGetC.pre x t.noMem = _ := (show ruleGetC.pre x t.noMem = DCells s.regs.r14.toBitVec 904#64 608#64 616#64 x.tab by rw [h14]; rfl).trans (get_open _ x hok.2.2.2.2 hp)
  unfold spFind at hr
  rw [hbox, ← hdx] at hmem ⊢
  rw [← hdx] at hR0 hR8
  have hmid := (⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hacc, hok, hsi⟩ : GMid x t s)
  clear hsp hbx hbp h12 h13 h15 hkept
  xrun hk
  ·
    rename_i hz
    rw [ite_eq_left hz] at hr
    xcut .miss
    · exact ⟨hmid, hr⟩
    · rw [hbox, ← hdx]; exact hm
    · show 0 < 2 * (n + 1) + 1; lia
  ·
    rename_i hz hne
    rw [ite_eq_right (by intro e; rw [e] at hz; exact absurd hz (by decide)), ite_eq_right (by rintro ⟨e, -⟩; rw [e, hax] at hne; simp at hne)] at hr
    xcut (.next (n + 1) p)
    · exact ⟨hmid, hax, hdx, h8, hp, by lia, by lia, hr⟩
    · rw [hbox, ← hdx]; exact hm
    · show 2 * (n + 1) < 2 * (n + 1) + 1; lia
  ·
    rename_i hz he hc
    have hc' := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_setWidth] at hc'
    rw [ite_eq_right (by intro e; rw [e] at hz; exact absurd hz (by decide)), ite_eq_left ⟨by rw [he, hax], by rw [hc', hsi]; exact Nat.mod_eq_of_lt hok.2.1⟩] at hr
    xcut (.found (x.tab.spares.w1 p))
    · exact ⟨hmid, rfl, hr⟩
    · rw [hbox, ← hdx]; exact hm
    · show 0 < 2 * (n + 1) + 1; lia
  ·
    rename_i hz he hc
    rw [ite_eq_right (by intro e; rw [e] at hz; exact absurd hz (by decide)), ite_eq_right (by
      rintro ⟨-, e⟩
      apply absurd hc
      rw [show BitVec.setWidth 32 (x.tab.spares.w1 p) = BitVec.setWidth 32 s.regs.rsi.toBitVec from BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_setWidth]; rw [e, hsi]; exact (Nat.mod_eq_of_lt hok.2.1).symm)]
      simp)] at hr
    xcut (.next (n + 1) p)
    · exact ⟨hmid, hax, hdx, h8, hp, by lia, by lia, hr⟩
    · rw [hbox, ← hdx]; exact hm
    · show 2 * (n + 1) < 2 * (n + 1) + 1; lia

theorem g_found {k : Nat} (hk : XInfixAt getSpareCode k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 64) :
    (gcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) (.found w) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hacc, hok, hsi⟩, hcx, hz⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hrs := hacc.2
  xrun hk
  xend
  refine get_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by
    rw [hz]; show (s.regs.rcx.toBitVec >>> 32).toNat = _; rw [hcx, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]) ?_
  rw [hsp] at hm
  exact hm

omit [XHost] in
theorem slot_lt {x : RArgs} (hok : DOK x.tab) : slot x < 2 ^ x.tab.lg ∧ 16 * slot x + 16 ≤ 16 * 2 ^ x.tab.lg ∧ 16 * slot x < 2 ^ 64 := by
  have h : slot x < 2 ^ x.tab.lg := slotOf_lt _ _ (by have := hok.lg_le; lia)
  have h2 : 2 ^ x.tab.lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.lg_le
  exact ⟨h, by lia, by lia⟩

theorem g_spare {k : Nat} (hk : XInfixAt getSpareCode k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (gcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) .spare := by
  xenter hk
  obtain ⟨hmid, hax, hdx, hr⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := hmid.2.1.2.2.2.2.1
  have hS : RdOK s.regs.r14.toBitVec 4096 := hmid.2.2.2.2.1.1.1
  have hsl := (slot_lt hmid.2.2.2.2.2.1.2.2.2.1).2.2
  have hbox : ruleGetC.pre x t.noMem = DCells s.regs.r14.toBitVec 904#64 608#64 616#64 x.tab := by rw [h14]; rfl
  rw [hbox] at hmem ⊢
  simp only [DCells] at hmem ⊢
  xrun hk
  xcut (.probe 16 (start (slot x)))
  · refine ⟨hmid, hax, ?_, by first | rfl | trivial, start_lt _, by first | trivial | decide, by first | trivial | decide, hr⟩
    rw [hdx, X86WP.bv_add_sub_cancel_left]
    exact start_bv (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsl)
  · rw [hbox]; simp only [DCells]; exact hm

theorem off_lt (x : RArgs) (R : SepProp) (ra : Int64) (t s : MachineData) : (gcuts x R ra t).meas .off s < 101 := by show 100 < 101; decide

theorem to_off {x : RArgs} {R P : SepProp} {ra : Int64} {t s u : MachineData} (h : GMid x t s) (e1 : u.regs.rsp = s.regs.rsp) (e2 : u.regs.rbx = s.regs.rbx) (e3 : u.regs.rbp = s.regs.rbp)
    (e4 : u.regs.r12 = s.regs.r12) (e5 : u.regs.r13 = s.regs.r13) (e6 : u.regs.r14 = s.regs.r14) (e7 : u.regs.r15 = s.regs.r15) (e8 : u.regs.rsi = s.regs.rsi) (e9 : u.df = s.df) (e10 : Kept s u)
    (hax : u.regs.rax.toBitVec = keyW x.c x.us) (hdx : u.regs.rdx.toBitVec = x.tab.base + BitVec.ofNat 64 (16 * slot x))
    (hr : ruleRead x.tab x.c x.cj x.us = spFind x.tab.spares (keyW x.c x.us) x.cj 16 (start (slot x)))
    (hm : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (DCells s.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ R)) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' ((gcuts x R ra t).Tgt (ruleGetC.Outcome 0 x R ra t) 101)) (Kraken.Labels.label! "rule_get__spare") u (SepProp.Satisfies P) := by
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨⟨hS, hT, hW⟩, hrs⟩, hok, hsi⟩ := h
  refine X86WP.Loop.exit_cut GCut.off rfl fun m hP => ⟨⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨⟨?_, hT, ?_⟩, ?_⟩, hok, ?_⟩, hax, hdx, hr⟩, ?_, off_lt x R ra t _⟩
  · exact e1.trans hsp
  · exact e2.trans hbx
  · exact e3.trans hbp
  · exact e4.trans h12
  · exact e5.trans h13
  · exact e6.trans h14
  · exact e7.trans h15
  · exact e9.trans hdf
  · exact ⟨e10.1.trans hkept.1, e10.2.1.trans hkept.2.1, e10.2.2.1.trans hkept.2.2.1, e10.2.2.2.trans hkept.2.2.2⟩
  · show RdOK u.regs.r14.toBitVec 4096; rw [e6]; exact hS
  · show WrOK (u.regs.r14.toBitVec + 56098816#64) 524288; rw [e6]; exact hW
  · show RdOK u.regs.rsp.toBitVec 8; rw [e1]; exact hrs
  · show u.regs.rsi.toBitVec.toNat = x.cj; rw [e8]; exact hsi
  · show SepProp.Satisfies ((u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ R)) m
    rw [memRegion_zero, SepProp.emp_sepConj, e1, ← h14]
    exact SepProp.Satisfies.mono hm hP

theorem to_off_code {x : RArgs} {R P : SepProp} {ra : Int64} {t s : MachineData} {K Y A : BitVec 64} {f : StatusFlags} (h : GMid x t s) (hax : K = keyW x.c x.us)
    (hdx : A = x.tab.base + BitVec.ofNat 64 (16 * slot x)) (hr : ruleRead x.tab x.c x.cj x.us = spFind x.tab.spares (keyW x.c x.us) x.cj 16 (start (slot x)))
    (hm : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (DCells s.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ R)) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' ((gcuts x R ra t).Tgt (ruleGetC.Outcome 0 x R ra t) 101)) (Kraken.Labels.label! "rule_get__spare")
      { regs := { rax := { toBitVec := K }, rbx := s.regs.rbx, rcx := { toBitVec := Y }, rdx := { toBitVec := A }, rsi := s.regs.rsi, rdi := s.regs.rdi, rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := s.regs.r8, r9 := s.regs.r9, r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }, zmms := s.zmms, status := f, df := s.df, dmem := s.dmem } (SepProp.Satisfies P) :=
  to_off (x := x) (R := R) (ra := ra) h rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hax hdx hr hm

theorem g_entry {k : Nat} (hk : XInfixAt getCode k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (gcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hmid, hdi, hdx⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨hS, hT, hW⟩, hrs⟩, ⟨hc, hcj, hus, hok, hl⟩, hsi⟩ := id hmid
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hbox : ruleGetC.pre x t.noMem = DCells s.regs.r14.toBitVec 904#64 608#64 616#64 x.tab := by rw [h14]; rfl
  rw [hbox] at hmem ⊢
  simp only [DCells] at hmem ⊢
  have hkey : s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = keyW x.c x.us := key_regs hdi hdx hc hus
  have hsiB : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.cj := bv_of_nat hsi hcj
  have hlen := hok.len
  have hT' : RdOK x.tab.base (16 * 2 ^ x.tab.lg) := hT
  xrun hk
  have hX := rule_off x.tab hok hkey hsiB
  obtain ⟨hsl, hsl2, hsl3⟩ := slot_lt hok
  generalize hXg : ((((s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) * 11400714819323198485#64 ^^^
      s.regs.rsi.toBitVec) * 11400714819323198485#64) >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (60 - x.tab.lg)))))).toNat &&& 63) &&&
      BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) = X at hX ⊢
  have hR0 : RdOK (x.tab.base + X) 8 := hT'.within (by rw [X86WP.bv_add_sub_cancel_left, hX]; exact (by lia : 16 * slot x + 8 ≤ 16 * 2 ^ x.tab.lg))
  have hR8 : RdOK (x.tab.base + X + 8#64) 4 := rd_slot hT' hX hsl2 8 4 (by lia)
  have hR12 : RdOK (x.tab.base + X + 12#64) 4 := rd_slot hT' hX hsl2 12 4 (by lia)
  clear hXg
  change X.toNat = 16 * slot x at hX
  have hXe : X = BitVec.ofNat 64 (16 * slot x) := BitVec.eq_of_toNat_eq (by rw [hX, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt hsl3).symm)
  have hw := tab_words (t := x.tab) (i := slot x) (by rw [hlen]; lia)
  rw [← hXe] at hw
  rw [hw, hkey]
  generalize hK : keyW x.c x.us = K
  generalize hA : x.tab.base + X = A at hR0 hR8 hR12 hw ⊢
  generalize hY : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 (60 - x.tab.lg)))) = Y
  clear hY
  have KW := fun _ : Unit => hw
  have KX : ∀ _ : Unit, A = x.tab.base + BitVec.ofNat 64 (16 * slot x) := fun _ => by rw [← hA, hXe]
  have KB := fun _ : Unit => hbox
  have KK := fun _ : Unit => hK
  clear hw hA hXe hX hK hbox hsl hsl2 hsl3 hT' hlen hkey hsiB hmem
  xrun hk
  ·
    rename_i he
    refine to_off_code hmid (KK ()).symm (KX ()) ((ruleRead_eq x).trans (ite_eq_right ?_)) (by rw [DCells, KW ()]; exact SepProp.entails_refl _)
    rintro ⟨e, -⟩
    apply absurd he
    rw [e, KK ()]
    simp
  ·
    rename_i he hc2
    refine to_off_code hmid (KK ()).symm (KX ()) ((ruleRead_eq x).trans (ite_eq_right ?_)) (by rw [DCells, KW ()]; exact SepProp.entails_refl _)
    rintro ⟨-, e⟩
    apply absurd hc2
    rw [show BitVec.setWidth 32 (x.tab.w1 (slot x)) = BitVec.setWidth 32 s.regs.rsi.toBitVec from BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_setWidth]; rw [e, hsi]; exact (Nat.mod_eq_of_lt hcj).symm)]
    simp
  ·
    rename_i he hc2
    have hc' := congrArg BitVec.toNat hc2
    simp only [BitVec.toNat_setWidth] at hc'
    xend
    refine get_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.tab.w1 (slot x) >>> 32))).toNat = _
      rw [ruleRead_eq, ite_eq_left ⟨he.symm.trans (KK ()).symm, by rw [hc', hsi]; exact Nat.mod_eq_of_lt hcj⟩]
      have := (x.tab.w1 (slot x)).isLt
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      lia
    · rw [KB (), DCells, KW (), ← hsp]; exact hm

theorem g_off {k : Nat} (hk : XInfixAt getCode k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (gcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) .off := by
  xenter hk
  xrun hk
  xcut .spare
  · exact hpre
  · exact hm

theorem rule_get_meets_code {k k2 : Nat} (hk : XInfixAt getCode k) (hk2 : XInfixAt getSpareCode k2) : ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hdi, hsi, hdx, hc, hcj, hus, hok, hl⟩ := hargs
  exact (gcuts x R ra t).runs_label
    (fun
      | .entry => g_entry hk x R ra t
      | .off => g_off hk x R ra t
      | .spare => g_spare hk2 x R ra t
      | .probe n p => g_probe hk2 x R ra t n p
      | .next n p => g_next hk2 x R ra t n p
      | .miss => g_miss hk2 x R ra t
      | .found w => g_found hk2 x R ra t w)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hacc, hstk.ret (by decide)⟩, ⟨hc, hcj, hus, hok, hl⟩, hsi⟩, hdi, hdx⟩ hmem

end ConLecheX86.F2.Prove.Kept.Spare
