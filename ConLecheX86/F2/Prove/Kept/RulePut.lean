import ConLecheX86.F2.Prove.Kept.RuleGetRun
import ConLecheX86.F2.Prove.Kept.RulePutC

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Kept (DImg DCells DOK keyW ruleHash slotOf_lt key_regs bv_of_nat rule_off leaf_ret)
open ConLecheX86.Model.RuleSpare (next start next_lt start_lt)
open ConLecheX86.F2.Prove.Kept.Spare

namespace ConLecheX86.F2.Prove.Kept.SparePut

def putB0 : Program := ⸨prog|
rule_put:
  cmpl $0, 16(%r15,%rdi,4)
  je rule_put__skip
  shlq $32, %rdx
  orq %rdi, %rdx
  movq %rcx, %r8
  shlq $32, %r8
  orq %rsi, %r8
  movabsq $11400714819323198485, %r9
  movq %rdx, %rax
  imulq %r9, %rax
  xorq %rsi, %rax
  imulq %r9, %rax
  movzbl 616(%r14), %ecx
  shrq %cl, %rax
  andq 608(%r14), %rax
  movq 904(%r14), %r9
  jmp rule_put_more⸩

def putGap : Program := ⸨prog|
  xorl %eax, %eax⸩

def putSkip : Program := ⸨prog|
rule_put__skip:
  retq⸩

def putCode : Program := putB0 ++ (putGap ++ putSkip)

def moreB0 : Program := ⸨prog|
rule_put_more:
  movq (%r9,%rax), %rcx
  testq %rcx, %rcx
  je rule_put_more__here
  cmpq %rdx, %rcx
  jne rule_put_more__move
  cmpl %esi, 8(%r9,%rax)
  je rule_put_more__here⸩

def moreB1 : Program := ⸨prog|
rule_put_more__move:
  movq 8(%r9,%rax), %rdi
  movq %rax, %r11
  andl $524272, %r11d
  movl $16, %r10d⸩

def moreB2 : Program := ⸨prog|
rule_put_more__probe:
  cmpq $0, 56098816(%r14,%r11)
  je rule_put_more__free
  cmpq %rcx, 56098816(%r14,%r11)
  jne rule_put_more__next
  cmpl %edi, 56098824(%r14,%r11)
  je rule_put_more__here⸩

def moreB3 : Program := ⸨prog|
rule_put_more__next:
  leaq 16(%r11), %rsi
  andl $240, %esi
  andq $-256, %r11
  orq %rsi, %r11
  subl $1, %r10d
  jne rule_put_more__probe
  movl $3, 3876(%r14)
  movl $0, 3892(%r14)
  jmp rule_put_more__here⸩

def moreB4 : Program := ⸨prog|
rule_put_more__free:
  movq %rcx, 56098816(%r14,%r11)
  movq %rdi, 56098824(%r14,%r11)⸩

def moreB5 : Program := ⸨prog|
rule_put_more__here:
  movq %rdx, (%r9,%rax)
  movq %r8, 8(%r9,%rax)
  retq⸩

def moreCode : Program := moreB0 ++ moreB1 ++ moreB2 ++ moreB3 ++ moreB4 ++ moreB5

variable [XHost]

def slot (x : PArgs) : Nat := x.tab.slotOf (ruleHash x.c x.cj x.us)
def key (x : PArgs) : BitVec 64 := keyW x.c x.us
def val (x : PArgs) : BitVec 64 := BitVec.ofNat 64 (x.cj + x.body * 2 ^ 32)

def Other (x : PArgs) : Prop := ¬ (x.tab.w0 (slot x) = 0#64 ∨ (x.tab.w0 (slot x) = key x ∧ (x.tab.w1 (slot x)).toNat % 2 ^ 32 = x.cj))

/-- What the walk leaves. -/
def kept (x : PArgs) (n p : Nat) : Option DImg := spKeep x.tab.spares (x.tab.w0 (slot x)) (x.tab.w1 (slot x)) n p

def PMid (x : PArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ (rulePutC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8) ∧
    (x.c < 2 ^ 32 ∧ x.cj < 2 ^ 32 ∧ x.us < 2 ^ 32 ∧ x.body < 2 ^ 32 ∧ DOK x.tab ∧ x.c + 4 < x.au.length ∧ x.au.length ≤ 2 ^ 32 ∧ x.tab.spare.length = 65536)

def PRegs (x : PArgs) (s : MachineData) : Prop :=
  s.regs.r9.toBitVec = x.tab.base ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * slot x) ∧ s.regs.rdx.toBitVec = key x ∧ s.regs.r8.toBitVec = val x ∧ (x.au.getD (x.c + 4) 0#32).toNat ≠ 0

inductive PCut | entry | skip | more | move | probe (n p : Nat) | next (n p : Nat) | free (p : Nat) | here (sp : DImg) (w : BitVec 32 × BitVec 32)

def PWalk (x : PArgs) (s : MachineData) (p : Nat) : Prop :=
  s.regs.rcx.toBitVec = x.tab.w0 (slot x) ∧ s.regs.rdi.toBitVec = x.tab.w1 (slot x) ∧ s.regs.r11.toBitVec = BitVec.ofNat 64 (16 * p) ∧ p < 32768 ∧ Other x

def PMem (x : PArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (tb : DImg) (w : BitVec 32 × BitVec 32) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    ((DCells t.regs.r14.toBitVec 904#64 608#64 616#64 tb ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ XwCells t.regs.r14.toBitVec w) ∗ R)

def pcuts (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts PCut where
  lab
    | .entry => "rule_put" | .skip => "rule_put__skip" | .more => "rule_put_more" | .move => "rule_put_more__move" | .probe .. => "rule_put_more__probe" | .next .. => "rule_put_more__next"
    | .free _ => "rule_put_more__free" | .here .. => "rule_put_more__here"
  pre
    | .entry => fun s => PMid x t s ∧ s.regs.rdi.toBitVec.toNat = x.c ∧ s.regs.rsi.toBitVec.toNat = x.cj ∧ s.regs.rdx.toBitVec.toNat = x.us ∧ s.regs.rcx.toBitVec.toNat = x.body
    | .skip => fun s => PMid x t s ∧ (x.au.getD (x.c + 4) 0#32).toNat = 0
    | .more => fun s => PMid x t s ∧ PRegs x s ∧ s.regs.rsi.toBitVec.toNat = x.cj
    | .move => fun s => PMid x t s ∧ PRegs x s ∧ s.regs.rcx.toBitVec = x.tab.w0 (slot x) ∧ Other x
    | .probe n p => fun s => PMid x t s ∧ PRegs x s ∧ PWalk x s p ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 n ∧ 0 < n ∧ n ≤ 16 ∧ kept x 16 (start (slot x)) = kept x n p
    | .next n p => fun s => PMid x t s ∧ PRegs x s ∧ PWalk x s p ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 n ∧ 0 < n ∧ n ≤ 16 ∧ kept x 16 (start (slot x)) = kept x (n - 1) (ConLecheX86.Model.RuleSpare.next p)
    | .free p => fun s => PMid x t s ∧ PRegs x s ∧ PWalk x s p ∧ kept x 16 (start (slot x)) = some (x.tab.spares.put p (x.tab.w0 (slot x)) (x.tab.w1 (slot x)))
    | .here sp w => fun s => PMid x t s ∧ PRegs x s ∧ (driveOut x.tab (slot x) (key x) x.cj).getD x.tab.spares = sp ∧ wordsNew x = w
  mem
    | .here sp w => fun s => SepProp.Satisfies (PMem x R ra t s (x.tab.setSpare sp.ws) w)
    | _ => fun s => SepProp.Satisfies (PMem x R ra t s x.tab x.xw)
  meas
    | .entry => fun _ => 101
    | .more => fun _ => 100
    | .move => fun _ => 99
    | .probe n _ => fun _ => 2 * n + 3
    | .next n _ => fun _ => 2 * n + 2
    | .free _ => fun _ => 1
    | .skip | .here .. => fun _ => 0

theorem put_ret {x : PArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ruleNew x) ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗
      XwCells t.regs.r14.toBitVec (wordsNew x)) ∗ R)) :
    rulePutC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  leaf_ret (P := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ruleNew x) ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ XwCells t.regs.r14.toBitVec (wordsNew x))
    rfl hrsp hdf hsaved hkept trivial (by rw [memRegion_zero, SepProp.emp_sepConj]; exact hm)

theorem p_skip {k : Nat} (hk : XInfixAt putCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) .skip := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hacc, -⟩, hz⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hrs := hacc.2
  simp only [PMem] at hmem ⊢
  xrun hk
  xend
  refine put_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
  rw [hsp] at hm
  rw [show ruleNew x = x.tab from by unfold ruleNew; rw [ite_eq_left hz], show wordsNew x = x.xw from by unfold wordsNew; rw [ite_eq_left hz]]
  exact hm

omit [XHost] in
theorem slot_lt {x : PArgs} (hok : DOK x.tab) : slot x < 2 ^ x.tab.lg ∧ 16 * slot x + 16 ≤ 16 * 2 ^ x.tab.lg ∧ 16 * slot x < 2 ^ 64 ∧ 2 * slot x + 1 < x.tab.ws.length := by
  have h : slot x < 2 ^ x.tab.lg := slotOf_lt _ _ (by have := hok.lg_le; lia)
  have h2 : 2 ^ x.tab.lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have h3 := hok.len
  exact ⟨h, by lia, by lia, by lia⟩

omit [XHost] in
theorem put_open (S : BitVec 64) (x : PArgs) (sp : List (BitVec 64)) (hok : DOK x.tab) :
    DCells S 904#64 608#64 616#64 (x.tab.setSpare sp) = (((x.tab.base + BitVec.ofNat 64 (16 * slot x)) ↦₆₄ x.tab.w0 (slot x)) ∗ ((x.tab.base + BitVec.ofNat 64 (16 * slot x) + 8#64) ↦₆₄ x.tab.w1 (slot x)) ∗
      TabRest x.tab (slot x) ∗ ((S + 904#64) ↦₆₄ x.tab.base) ∗ ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) ∗ ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - x.tab.lg)) ∗ ((S + 56098816#64) ↦₆₄* sp)) := by
  have h := tab_words (t := x.tab) (i := slot x) (slot_lt hok).2.2.2
  show ((S + 904#64) ↦₆₄ x.tab.base) ∗ ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) ∗ ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - x.tab.lg)) ∗ (x.tab.base ↦₆₄* x.tab.ws) ∗ ((S + 56098816#64) ↦₆₄* sp) = _
  rw [h]; ac_rfl

omit [XHost] in
theorem put_close (S : BitVec 64) (x : PArgs) (sp : List (BitVec 64)) (a b : BitVec 64) (hok : DOK x.tab) :
    DCells S 904#64 608#64 616#64 ((x.tab.put (slot x) a b).setSpare sp) = (((x.tab.base + BitVec.ofNat 64 (16 * slot x)) ↦₆₄ a) ∗ ((x.tab.base + BitVec.ofNat 64 (16 * slot x) + 8#64) ↦₆₄ b) ∗
      TabRest x.tab (slot x) ∗ ((S + 904#64) ↦₆₄ x.tab.base) ∗ ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) ∗ ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - x.tab.lg)) ∗ ((S + 56098816#64) ↦₆₄* sp)) := by
  have hl := (slot_lt hok).2.2.2
  have h := tab_words (t := x.tab.put (slot x) a b) (i := slot x) (by unfold DImg.put; rw [List.length_set, List.length_set]; exact hl)
  rw [slot_w0 hl, slot_w1 hl, tabRest_put] at h
  show ((S + 904#64) ↦₆₄ x.tab.base) ∗ ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) ∗ ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - x.tab.lg)) ∗
    ((x.tab.put (slot x) a b).base ↦₆₄* (x.tab.put (slot x) a b).ws) ∗ ((S + 56098816#64) ↦₆₄* sp) = _
  rw [h]
  show ((S + 904#64) ↦₆₄ x.tab.base) ∗ _ = _
  ac_rfl

theorem p_here {k : Nat} (hk : XInfixAt moreCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) (sp : DImg) (w : BitVec 32 × BitVec 32) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) (.here sp w) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨hS, hT, -, -⟩, hrs⟩, -, -, -, -, hok, -, -, -⟩, ⟨h9, hax, hdx, h8, hg⟩, hd, hw⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hs1, hs2, hs3, hs4⟩ := slot_lt hok
  have hT' : WrOK x.tab.base (16 * 2 ^ x.tab.lg) := hT
  have hW0 : WrOK (s.regs.r9.toBitVec + s.regs.rax.toBitVec) 8 := by
    rw [h9, hax]; exact hT'.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
  have hW1 : WrOK (s.regs.r9.toBitVec + s.regs.rax.toBitVec + 8#64) 8 := by
    rw [h9, hax]; exact hT'.within (by rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia)
  simp only [PMem] at hmem ⊢
  rw [put_open _ _ _ hok, ← h9, ← hax] at hmem ⊢
  have hnew : ruleNew x = (x.tab.put (slot x) (key x) (val x)).setSpare sp.ws := by
    unfold ruleNew; rw [ite_eq_right hg]; unfold putSlot; rw [← hd]; rfl
  xrun hk
  xend
  refine put_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
  rw [hnew, hw, put_close _ _ _ _ _ hok, ← h9, ← hax, ← hdx, ← h8, ← hsp]
  xsep hm

omit [XHost] in
theorem spare_open (S : BitVec 64) (x : PArgs) {sp : DImg} (hs : SpOK sp) {p : Nat} (hp : p < 32768) :
    DCells S 904#64 608#64 616#64 (x.tab.setSpare sp.ws) = (((S + BitVec.ofNat 64 (16 * p) + 56098816#64) ↦₆₄ sp.w0 p) ∗ ((S + BitVec.ofNat 64 (16 * p) + 56098824#64) ↦₆₄ sp.w1 p) ∗
      SpRest S p sp ∗ ((S + 904#64) ↦₆₄ x.tab.base) ∗ ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) ∗ ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - x.tab.lg)) ∗ (x.tab.base ↦₆₄* x.tab.ws)) := by
  have h := sp_words S hs hp
  unfold SpCells at h
  show ((S + 904#64) ↦₆₄ x.tab.base) ∗ ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) ∗ ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - x.tab.lg)) ∗ (x.tab.base ↦₆₄* x.tab.ws) ∗ ((S + 56098816#64) ↦₆₄* sp.ws) = _
  rw [h]; ac_rfl

omit [XHost] in
theorem drive_other {x : PArgs} (ho : Other x) : driveOut x.tab (slot x) (key x) x.cj = kept x 16 (start (slot x)) := by
  unfold driveOut; rw [ite_eq_right ho]; rfl

omit [XHost] in
theorem drive_none {x : PArgs} (ho : ¬ Other x) : driveOut x.tab (slot x) (key x) x.cj = some x.tab.spares := by
  unfold driveOut; rw [ite_eq_left (Classical.not_not.1 ho)]

omit [XHost] in
theorem words_some {x : PArgs} (hg : (x.au.getD (x.c + 4) 0#32).toNat ≠ 0) {t : DImg} (h : driveOut x.tab (slot x) (key x) x.cj = some t) : wordsNew x = x.xw := by
  unfold wordsNew
  rw [ite_eq_right hg, show driveOut x.tab (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us) x.cj = some t from h]
  rfl

omit [XHost] in
theorem words_none {x : PArgs} (hg : (x.au.getD (x.c + 4) 0#32).toNat ≠ 0) (h : driveOut x.tab (slot x) (key x) x.cj = none) : wordsNew x = asleepW := by
  unfold wordsNew
  rw [ite_eq_right hg, show driveOut x.tab (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us) x.cj = none from h]
  rfl

theorem p_free {k : Nat} (hk : XInfixAt moreCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) (p : Nat) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) (.free p) := by
  xenter hk
  obtain ⟨hmid, hregs, ⟨hcx, hdi, h11, hp, ho⟩, hr⟩ := hpre
  have hls : SpOK x.tab.spares := hmid.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := hmid.2.2.2.2.1.1.2.2.2
  obtain ⟨hR0, hR8⟩ := sp_ok hW hp
  rw [← h11] at hR0 hR8
  have hsp' : SpOK (x.tab.spares.put p (x.tab.w0 (slot x)) (x.tab.w1 (slot x))) := put_spOK hls _ _ _
  simp only [PMem] at hmem ⊢
  have h14 : s.regs.r14 = t.regs.r14 := hmid.2.1.2.2.2.2.1
  rw [show x.tab = x.tab.setSpare x.tab.spares.ws from rfl, spare_open _ x hls hp, ← h14, ← h11] at hmem
  rw [show DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (x.tab.setSpare x.tab.spares.ws) from rfl, spare_open _ x hls hp, ← h14, ← h11]
  xrun hk
  have hd := (drive_other ho).trans hr
  xcut (.here (x.tab.spares.put p (x.tab.w0 (slot x)) (x.tab.w1 (slot x))) x.xw)
  · exact ⟨hmid, hregs, by rw [hd]; rfl, words_some hregs.2.2.2.2 hd⟩
  · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]
    rw [spare_open _ x hsp' hp, put_w0 hls hp, put_w1 hls hp, spRest_put, ← h14, ← h11, ← hcx, ← hdi]
    xsep hm

theorem p_probe {k : Nat} (hk : XInfixAt moreCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) (n p : Nat) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) (.probe n p) := by
  xenter hk
  obtain ⟨hmid, hregs, hwalk, h10, h0, hn, hr⟩ := hpre
  obtain ⟨hcx, hdi, h11, hp, ho⟩ := id hwalk
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hls : SpOK x.tab.spares := hmid.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hR0, hR8⟩ := sp_ok hmid.2.2.2.2.1.1.2.2.2 hp
  rw [← h11] at hR0 hR8
  have h14 : s.regs.r14 = t.regs.r14 := hmid.2.1.2.2.2.2.1
  have hbox : DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = _ := (show DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (x.tab.setSpare x.tab.spares.ws) from rfl).trans (spare_open _ x hls hp)
  rw [← h14, ← h11] at hbox
  have KB := fun _ : Unit => hbox
  simp only [PMem] at hmem ⊢
  rw [← h14] at hmem ⊢
  rw [hbox] at hmem ⊢
  clear hbox
  have hr' : kept x 16 (start (slot x)) = if x.tab.spares.w0 p = 0#64 then some (x.tab.spares.put p (x.tab.w0 (slot x)) (x.tab.w1 (slot x)))
      else if x.tab.spares.w0 p = x.tab.w0 (slot x) ∧ (x.tab.spares.w1 p).toNat % 2 ^ 32 = (x.tab.w1 (slot x)).toNat % 2 ^ 32 then some x.tab.spares else kept x n (ConLecheX86.Model.RuleSpare.next p) := hr
  have hoth := drive_other ho
  xrun hk
  ·
    rename_i hz
    rw [ite_eq_left hz] at hr'
    xcut (.free p)
    · exact ⟨hmid, hregs, hwalk, hr'⟩
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [← h14, KB ()]; xsep hm
    · show 1 < 2 * (n + 1) + 3; lia
  ·
    rename_i hz hne
    rw [ite_eq_right (by intro e; rw [e] at hz; exact absurd hz (by decide)), ite_eq_right (by rintro ⟨e, -⟩; rw [e, hcx] at hne; simp at hne)] at hr'
    xcut (.next (n + 1) p)
    · exact ⟨hmid, hregs, hwalk, h10, by lia, by lia, hr'⟩
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [← h14, KB ()]; xsep hm
    · show 2 * (n + 1) + 2 < 2 * (n + 1) + 3; lia
  ·
    rename_i hz he hc
    have hc' := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_setWidth] at hc'
    rw [ite_eq_right (by intro e; rw [e] at hz; exact absurd hz (by decide)), ite_eq_left ⟨by rw [he, hcx], by rw [hc', hdi]⟩] at hr'
    have hd := hoth.trans hr'
    xcut (.here x.tab.spares x.xw)
    · exact ⟨hmid, hregs, by rw [hd]; rfl, words_some hregs.2.2.2.2 hd⟩
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [show x.tab.setSpare x.tab.spares.ws = x.tab from rfl, ← h14, KB ()]; xsep hm
    · show 0 < 2 * (n + 1) + 3; lia
  ·
    rename_i hz he hc
    rw [ite_eq_right (by intro e; rw [e] at hz; exact absurd hz (by decide)), ite_eq_right (by
      rintro ⟨-, e⟩
      apply absurd hc
      rw [show BitVec.setWidth 32 (x.tab.spares.w1 p) = BitVec.setWidth 32 s.regs.rdi.toBitVec from BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_setWidth]; rw [e, hdi])]
      simp)] at hr'
    xcut (.next (n + 1) p)
    · exact ⟨hmid, hregs, hwalk, h10, by lia, by lia, hr'⟩
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [← h14, KB ()]; xsep hm
    · show 2 * (n + 1) + 2 < 2 * (n + 1) + 3; lia

theorem p_next {k : Nat} (hk : XInfixAt moreCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) (n p : Nat) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) (.next n p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hacc, hok⟩, ⟨h9, hax, hdx, h8, hg⟩, ⟨hcx, hdi, h11, hp, ho⟩, h10, h0, hn, hr⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1.1
  have hoth := drive_other ho
  simp only [PMem, XwCells] at hmem ⊢
  rw [← h14] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    rw [h10] at hz
    have h1 : n ≠ 1 := fun e => by rw [(left_one hn).2 e] at hz; exact absurd hz (by decide)
    xcut (.probe (n - 1) (ConLecheX86.Model.RuleSpare.next p))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hacc, hok⟩, ⟨h9, hax, hdx, h8, hg⟩, ⟨hcx, hdi, ?_, next_lt hp, ho⟩, ?_, by lia, by lia, hr⟩
      · rw [h11]; exact next_bv hp
      · rw [h10]; exact left_bv h0 hn
    · simp only [PMem, XwCells, memRegion_zero, SepProp.emp_sepConj]; rw [← h14]; xsep hm
    · show 2 * (n - 1) + 3 < 2 * n + 2; lia
  ·
    rename_i hz
    rw [h10] at hz
    have h1 : n = 1 := (left_one hn).1 hz
    have hd : driveOut x.tab (slot x) (key x) x.cj = none := hoth.trans (hr.trans (by rw [h1]; rfl))
    xcut (.here x.tab.spares asleepW)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hacc, hok⟩, ⟨h9, hax, hdx, h8, hg⟩, by rw [hd]; rfl, words_none hg hd⟩
    · simp only [PMem, XwCells, memRegion_zero, SepProp.emp_sepConj]
      rw [show x.tab.setSpare x.tab.spares.ws = x.tab from rfl, show asleepW.1 = 3#32 from rfl, show asleepW.2 = 0#32 from rfl, ← h14]
      xsep hm
    · show 0 < 2 * n + 2; lia

theorem p_move {k : Nat} (hk : XInfixAt moreCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) .move := by
  xenter hk
  obtain ⟨hmid, hregs, hcx, ho⟩ := hpre
  obtain ⟨h9, hax, hdx, h8, hg⟩ := id hregs
  have hok : DOK x.tab := hmid.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hs1, hs2, hs3, hs4⟩ := slot_lt hok
  have hT' : WrOK x.tab.base (16 * 2 ^ x.tab.lg) := hmid.2.2.2.2.1.1.2.1
  have hR1 : RdOK (s.regs.r9.toBitVec + s.regs.rax.toBitVec + 8#64) 8 := by
    rw [h9, hax]; exact RdOK.of_wr (hT'.within (by rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia))
  have hbox : DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = _ := (show DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (x.tab.setSpare x.tab.spares.ws) from rfl).trans (put_open _ x _ hok)
  rw [← h9, ← hax] at hbox
  have KB := fun _ : Unit => hbox
  simp only [PMem] at hmem ⊢
  rw [hbox] at hmem ⊢
  clear hbox
  xrun hk
  xcut (.probe 16 (start (slot x)))
  · refine ⟨hmid, hregs, ⟨hcx, by first | rfl | trivial, ?_, start_lt _, ho⟩, by first | rfl | trivial, by first | trivial | decide, by first | trivial | decide, rfl⟩
    rw [hax]
    exact start_bv (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hs3)
  · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [KB ()]; xsep hm

theorem p_more {k : Nat} (hk : XInfixAt moreCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) .more := by
  xenter hk
  obtain ⟨hmid, hregs, hsi⟩ := hpre
  obtain ⟨h9, hax, hdx, h8, hg⟩ := id hregs
  have hcj : x.cj < 2 ^ 32 := hmid.2.2.2.2.2.2.1
  have hok : DOK x.tab := hmid.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hs1, hs2, hs3, hs4⟩ := slot_lt hok
  have hT' : WrOK x.tab.base (16 * 2 ^ x.tab.lg) := hmid.2.2.2.2.1.1.2.1
  have hR0 : RdOK (s.regs.r9.toBitVec + s.regs.rax.toBitVec) 8 := by
    rw [h9, hax]; exact RdOK.of_wr (hT'.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia))
  have hR1 : RdOK (s.regs.r9.toBitVec + s.regs.rax.toBitVec + 8#64) 4 := by
    rw [h9, hax]; exact RdOK.of_wr (hT'.within (by rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia))
  have hbox : DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = _ := (show DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (x.tab.setSpare x.tab.spares.ws) from rfl).trans (put_open _ x _ hok)
  rw [← h9, ← hax] at hbox
  have KB := fun _ : Unit => hbox
  simp only [PMem] at hmem ⊢
  rw [hbox] at hmem ⊢
  clear hbox
  xrun hk
  ·
    rename_i hz
    have hd := drive_none (x := x) (fun h => h (.inl hz))
    xcut (.here x.tab.spares x.xw)
    · exact ⟨hmid, hregs, by rw [hd]; rfl, words_some hg hd⟩
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [show x.tab.setSpare x.tab.spares.ws = x.tab from rfl, KB ()]; xsep hm
  ·
    rename_i hz hne
    xcut .move
    · refine ⟨hmid, hregs, by first | rfl | trivial, ?_⟩
      rintro (e | ⟨e, -⟩)
      · rw [e] at hz; exact absurd hz (by decide)
      · rw [e, hdx] at hne; simp at hne
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [KB ()]; xsep hm
  ·
    rename_i hz he hc
    have hc' := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_setWidth] at hc'
    have hd := drive_none (x := x) (fun h => h (.inr ⟨by rw [he, hdx], by rw [hc', hsi]; exact Nat.mod_eq_of_lt hcj⟩))
    xcut (.here x.tab.spares x.xw)
    · exact ⟨hmid, hregs, by rw [hd]; rfl, words_some hg hd⟩
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [show x.tab.setSpare x.tab.spares.ws = x.tab from rfl, KB ()]; xsep hm
  ·
    rename_i hz he hc
    xcut .move
    · refine ⟨hmid, hregs, by first | rfl | trivial, ?_⟩
      rintro (e | ⟨-, e⟩)
      · rw [e] at hz; exact absurd hz (by decide)
      · apply absurd hc
        rw [show BitVec.setWidth 32 (x.tab.w1 (slot x)) = BitVec.setWidth 32 s.regs.rsi.toBitVec from BitVec.eq_of_toNat_eq (by
          simp only [BitVec.toNat_setWidth]; rw [e, hsi]; exact (Nat.mod_eq_of_lt hcj).symm)]
        simp
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [KB ()]; xsep hm

theorem more_lt (x : PArgs) (R : SepProp) (ra : Int64) (t s : MachineData) : (pcuts x R ra t).meas .more s < 101 := by show 100 < 101; decide

theorem to_more {x : PArgs} {R P : SepProp} {ra : Int64} {t s u : MachineData} (h : PMid x t s) (e1 : u.regs.rsp = s.regs.rsp) (e2 : u.regs.rbx = s.regs.rbx) (e3 : u.regs.rbp = s.regs.rbp)
    (e4 : u.regs.r12 = s.regs.r12) (e5 : u.regs.r13 = s.regs.r13) (e6 : u.regs.r14 = s.regs.r14) (e7 : u.regs.r15 = s.regs.r15) (e8 : u.regs.rsi = s.regs.rsi) (e9 : u.df = s.df) (e10 : Kept s u)
    (hr : PRegs x u) (hsi : s.regs.rsi.toBitVec.toNat = x.cj)
    (hm : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ XwCells t.regs.r14.toBitVec x.xw) ∗ R)) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' ((pcuts x R ra t).Tgt (rulePutC.Outcome 0 x R ra t) 101)) (Kraken.Labels.label! "rule_put_more") u (SepProp.Satisfies P) := by
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨⟨hS, hT, hB, hW⟩, hrs⟩, hok⟩ := h
  refine X86WP.Loop.exit_cut PCut.more rfl fun m hP => ⟨⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨⟨?_, hT, ?_, ?_⟩, ?_⟩, hok⟩, hr, ?_⟩, ?_, more_lt x R ra t _⟩
  · exact e1.trans hsp
  · exact e2.trans hbx
  · exact e3.trans hbp
  · exact e4.trans h12
  · exact e5.trans h13
  · exact e6.trans h14
  · exact e7.trans h15
  · exact e9.trans hdf
  · exact ⟨e10.1.trans hkept.1, e10.2.1.trans hkept.2.1, e10.2.2.1.trans hkept.2.2.1, e10.2.2.2.trans hkept.2.2.2⟩
  · show WrOK u.regs.r14.toBitVec 4096; rw [e6]; exact hS
  · show RdOK u.regs.r15.toBitVec (4 * x.au.length); rw [e7]; exact hB
  · show WrOK (u.regs.r14.toBitVec + 56098816#64) 524288; rw [e6]; exact hW
  · show RdOK u.regs.rsp.toBitVec 8; rw [e1]; exact hrs
  · show u.regs.rsi.toBitVec.toNat = x.cj; rw [e8]; exact hsi
  · show SepProp.Satisfies (PMem x R ra t u x.tab x.xw) m
    rw [PMem, memRegion_zero, SepProp.emp_sepConj, e1]
    exact SepProp.Satisfies.mono hm hP

theorem to_more_code {x : PArgs} {R P : SepProp} {ra : Int64} {t s : MachineData} {X Y K V B : BitVec 64} {f : StatusFlags} (h : PMid x t s) (hX : X = BitVec.ofNat 64 (16 * slot x)) (hK : K = key x) (hV : V = val x)
    (hB : B = x.tab.base) (hg : (x.au.getD (x.c + 4) 0#32).toNat ≠ 0) (hsi : s.regs.rsi.toBitVec.toNat = x.cj)
    (hm : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ XwCells t.regs.r14.toBitVec x.xw) ∗ R)) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' ((pcuts x R ra t).Tgt (rulePutC.Outcome 0 x R ra t) 101)) (Kraken.Labels.label! "rule_put_more")
      { regs := { rax := { toBitVec := X }, rbx := s.regs.rbx, rcx := { toBitVec := Y }, rdx := { toBitVec := K }, rsi := s.regs.rsi, rdi := s.regs.rdi, rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := { toBitVec := V }, r9 := { toBitVec := B }, r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }, zmms := s.zmms, status := f, df := s.df, dmem := s.dmem } (SepProp.Satisfies P) :=
  to_more (x := x) (R := R) (ra := ra) h rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨hB, hX, hK, hV, hg⟩ hsi hm

theorem p_entry {k : Nat} (hk : XInfixAt putCode k) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hmid, hdi, hsi, hdx, hcx⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨hS, hT, hB, hW⟩, hrs⟩, ⟨hc, hcj, hus, hbd, hok, hc2, hwl, hl⟩⟩ := id hmid
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hkey : s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = key x := key_regs hdi hdx hc hus
  have hval : s.regs.rcx.toBitVec <<< 32 ||| s.regs.rsi.toBitVec = val x := key_regs hsi hcx hcj hbd
  have hsiB : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.cj := bv_of_nat hsi hcj
  have hX := rule_off x.tab hok hkey hsiB
  have hsl := (slot_lt hok).2.2.1
  have hbox : DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab = DCells s.regs.r14.toBitVec 904#64 608#64 616#64 x.tab := by rw [h14]
  have hau : X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.au := by rw [h15]
  have KB := fun _ : Unit => hbox
  have KA := fun _ : Unit => hau
  simp only [PMem] at hmem ⊢
  rw [hbox, hau] at hmem ⊢
  simp only [DCells] at hmem ⊢
  clear hbox hau
  have hs3 := (slot_lt hok).2.2.1
  have hg : ∀ {b : Bool}, (x.au.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = b → ((x.au.getD (x.c + 4) 0#32).toNat = 0 ↔ b = true) := by
    intro b h
    rw [← h, hdi]
    constructor
    · intro e; exact beq_iff_eq.2 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    · intro e; rw [beq_iff_eq.1 e]; rfl
  xstep 40
  ·
    rename_i hz
    have hz' := (hg (b := true) (by rw [hz]; rfl)).2 rfl
    clear hX hkey hval hg
    xcut .skip
    · exact ⟨hmid, hz'⟩
    · simp only [PMem, memRegion_zero, SepProp.emp_sepConj]; rw [KB (), KA ()]; simp only [DCells]
      xsep hm
  ·
    have hz : (x.au.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    have hz' : (x.au.getD (x.c + 4) 0#32).toNat ≠ 0 := fun e => Bool.false_ne_true ((hg hz).1 e)
    generalize hXg : ((((s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) * 11400714819323198485#64 ^^^
        s.regs.rsi.toBitVec) * 11400714819323198485#64) >>>
        ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
          (BitVec.ofNat 64 (60 - x.tab.lg)))))).toNat &&& 63) &&&
        BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) = X at hX ⊢
    generalize hKg : s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = K at hkey ⊢
    generalize hVg : s.regs.rcx.toBitVec <<< 32 ||| s.regs.rsi.toBitVec = V at hval ⊢
    clear hXg hKg hVg
    have hXe : X = BitVec.ofNat 64 (16 * slot x) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs3]; exact hX)
    refine to_more_code hmid hXe hkey hval rfl hz' hsi ?_
    rw [KB (), KA ()]; simp only [DCells]
    exact SepProp.entails_refl _

theorem rule_put_meets_code {k k2 : Nat} (hk : XInfixAt putCode k) (hk2 : XInfixAt moreCode k2) : rulePutC.Meets 0 (Kraken.Labels.label! "rule_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hdi, hsi, hdx, hcx, hrest⟩ := hargs
  exact (pcuts x R ra t).runs_label
    (fun
      | .entry => p_entry hk x R ra t
      | .skip => p_skip hk x R ra t
      | .more => p_more hk2 x R ra t
      | .move => p_move hk2 x R ra t
      | .probe n p => p_probe hk2 x R ra t n p
      | .next n p => p_next hk2 x R ra t n p
      | .free p => p_free hk2 x R ra t p
      | .here sp w => p_here hk2 x R ra t sp w)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hacc, hstk.ret (by decide)⟩, hrest⟩, hdi, hsi, hdx, hcx⟩ hmem

end ConLecheX86.F2.Prove.Kept.SparePut
