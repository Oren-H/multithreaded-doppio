import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.PfNatRun
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Prove.F1.PsNatVal
import ConLecheX86.Prove.F1.SwarBsr
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F1.PsLinesBytes

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsLines (Win win_cmp bytesU_drop)
open ConLecheX86.Prove.F1.PsNat (NatRes dist parse_pos parse_negzero val_lt val_succ digits_le_lf isD_of_ult
  not_isD_of_ult digit_val step_val not_isDigit_of entry_n)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr low8_eq_minus_iff)

namespace ConLecheX86.Hand.Prove.F1.PsLinesCopy

/-! ## The code, over the label names -/

/-- The label names of one copy. -/
structure CLabs where
  zero : String
  nodigit : String
  long : String
  l8 : String
  body : String
  test : String
  none : String
  ret : String
  sep : String

/-- A jump target at a label. -/
def jl (l : String) : RelRegOrMem := .rel (.sub (.label l) .after_current_instruction)

/-- The head: the first eight bytes at `rdi` read and tested; one to seven digits are folded into `rax`, with
`rdx` at their end. -/
def headT (ℓ : CLabs) : Program := ⸨prog|
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ❰ℓ.long❱
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ❰ℓ.nodigit❱
  testb %al, %al
  je ❰ℓ.zero❱
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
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
  shrq $32, %rax⸩

/-- A leading `0`: the number `0` when one digit was seen, else a give-up. -/
def bZero (ℓ : CLabs) : Program := ⸨prog|
❰ℓ.zero❱:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ❰jl ℓ.ret❱⸩

/-- No digit at the field: `-0` is the number `0`, `-` followed by anything else a give-up, any other byte the
nil return. -/
def bNoDig (ℓ : CLabs) : Program := ⸨prog|
❰ℓ.nodigit❱:
  cmpb $29, %al
  jne ❰ℓ.none❱
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ❰jl ℓ.ret❱⸩

/-- Eight digits: a leading `0` is a give-up; else the eight are folded into `rax`, `rdx` at the ninth byte. -/
def bLong (ℓ : CLabs) : Program := ⸨prog|
❰ℓ.long❱:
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
  leaq 8(%rdi), %rdx⸩

/-- The ninth byte: a digit goes on in the digit loop, any other byte ends the number. -/
def bL8 (ℓ : CLabs) : Program := ⸨prog|
❰ℓ.l8❱:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ❰ℓ.body❱
  jmp ❰jl ℓ.ret❱⸩

/-- One more digit. -/
def bBody (ℓ : CLabs) : Program := ⸨prog|
❰ℓ.body❱:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- The digit loop's test: another digit, or the end (more than nineteen digits are a give-up). -/
def bTest (ℓ : CLabs) : Program := ⸨prog|
❰ℓ.test❱:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ❰ℓ.body❱
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ❰jl ℓ.ret❱⸩

/-- The nil return. -/
def bNone (ℓ : CLabs) : Program := ⸨prog|
❰ℓ.none❱:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ❰jl ℓ.ret❱⸩

/-- The second part of the copy, with `tl` the end of the `ℓ.long` block. -/
def outT (ℓ : CLabs) (tl : Program) : Program :=
  bZero ℓ ++ bNoDig ℓ ++ bLong ℓ ++ tl ++ bL8 ℓ ++ bBody ℓ ++ bTest ℓ ++ bNone ℓ

/-! ### The ends of the `ℓ.long` block: the caller's separator test and save -/

/-- Separator `},"i` (four bytes), save to `r9`. -/
def tailL9 (ℓ : CLabs) : Program := ⸨prog|
  cmpl $1763847293, (%rdx)
  jne ❰ℓ.l8❱
  movq %rax, %r9
  jmp ❰jl ℓ.sep❱⸩

/-- Separator `},"i` (four bytes), save to `r10`. -/
def tailL10 (ℓ : CLabs) : Program := ⸨prog|
  cmpl $1763847293, (%rdx)
  jne ❰ℓ.l8❱
  movq %rax, %r10
  jmp ❰jl ℓ.sep❱⸩

/-- Separator `,"name":` (eight bytes), save to `r8`. -/
def tailQ8 (ℓ : CLabs) : Program := ⸨prog|
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne ❰ℓ.l8❱
  movq %rax, %r8
  jmp ❰jl ℓ.sep❱⸩

/-- Separator `,"type":` (eight bytes), save to `r9`. -/
def tailQ9 (ℓ : CLabs) : Program := ⸨prog|
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne ❰ℓ.l8❱
  movq %rax, %r9
  jmp ❰jl ℓ.sep❱⸩

/-- Separator `}}` (two bytes), no save. -/
def tailW (ℓ : CLabs) : Program := ⸨prog|
  cmpw $32125, (%rdx)
  jne ❰ℓ.l8❱
  jmp ❰jl ℓ.sep❱⸩

/-! ## What holds along the copy -/

/-- The registers the copy does not write (it writes `rax`, `rcx`, `rdx` and the flags). -/
def Fr (s s' : MachineData) : Prop :=
  s'.regs.rbx = s.regs.rbx ∧ s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.rsi = s.regs.rsi ∧
    s'.regs.rdi = s.regs.rdi ∧ s'.regs.r8 = s.regs.r8 ∧ s'.regs.r9 = s.regs.r9 ∧ s'.regs.r10 = s.regs.r10 ∧
    s'.regs.r11 = s.regs.r11 ∧ s'.regs.r12 = s.regs.r12 ∧ s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧
    s'.regs.r15 = s.regs.r15 ∧ s'.df = s.df ∧ s'.zmms = s.zmms

/-- `Fr` of two states whose fields are the same terms. -/
macro "fr_rfl" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

variable [XHost]

/-- A number read at the field `A`: `NatRes` without its two registers. -/
def NF (A : LineArgs) (n v : Nat) : Prop :=
  v < 10 ^ 19 ∧ n ≤ A.L.length ∧ 0x0A#8 ∉ A.L.take n ∧
    ConLeche.Json.parseNumber (line A.L) = some ((v : Int), (line A.L).drop n)

/-- At `ℓ.zero`. -/
def ZeroP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, A.L[0]'(by omega) = 0x30#8 ∧
    ∃ n, ∃ hn : n < 8, 1 ≤ n ∧ (∀ i (hi : i < n), IsD (A.L[i]'(by omega))) ∧ ¬ IsD (A.L[n]'(by omega)) ∧
      (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 8 * n

/-- At `ℓ.nodigit`. -/
def NoDigP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, s.regs.rax.toBitVec = xw A.L ∧ ¬ IsD (A.L[0]'(by omega))

/-- At `ℓ.long`. -/
def LongP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, s.regs.rax.toBitVec = xw A.L ∧ ∀ i (hi : i < 8), IsD (A.L[i]'(by omega))

/-- At `ℓ.l8`: eight digits, the first no `0`, folded into `rax`; `rdx` at the ninth byte. -/
def L8P (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h9 : 8 < A.L.length, (∀ i (hi : i < 8), IsD (A.L[i]'(by omega))) ∧ A.L[0]'(by omega) ≠ 0x30#8 ∧
      s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8)

/-- At `ℓ.test`. -/
def TestP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ m, ∃ _ : m < A.L.length, 8 ≤ m ∧ s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 m ∧
      (∀ i (hi : i < m), IsD (A.L[i]'(by omega))) ∧ A.L[0]'(by omega) ≠ 0x30#8 ∧
      s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L m)

/-- At the caller's join: what `pf_nat` returns. -/
def RetP (A : LineArgs) (s : MachineData) : Prop :=
  NatRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec ∨ NilRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec

/-- What the caller gives the copy's second part: its own facts `B`, kept by every state that keeps the registers
of `Fr`; the field's bytes readable in the memory `P r` (`r` the state's `rsp`); the runs from the join and from a
give-up. -/
structure CopyH (ℓ : CLabs) (A : LineArgs) (B : MachineData → Prop) (P : BitVec 64 → SepProp)
    (T : MachineState → Prop) : Prop where
  fr : ∀ s s', B s → Fr s s' → B s'
  rd : ∀ (r : BitVec 64) (i : Nat) (w : Width) (addr : BitVec 64), i + w.bytes ≤ A.L.length →
    addr = A.p + BitVec.ofNat 64 i →
    X86WP.MemRd (SepProp.Satisfies (P r)) addr w (wordOfBytes w ((A.L.drop i).take w.bytes))
  ret : ∀ s, B s → RetP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! ℓ.ret) s T
  fin : ∀ (a : Int64) (s s' : MachineData), ConLecheX86.Prove.Exit.GiveUp a → B s → Fr s s' →
    SepProp.Satisfies (P s'.regs.rsp.toBitVec) s'.dmem → Runs a s' T

/-! ## The cut table of the second part -/

inductive CCut where
  | zero | nodigit | lng | l8 | test

/-- The cut table of the second part, at the field `A`, with the caller's facts `B` and the memory `P` at the cut's
`rsp` (the copy writes no memory). The measure falls from the entries to `ℓ.l8` and in the digit loop by the bytes left. -/
def ccuts (ℓ : CLabs) (A : LineArgs) (B : MachineData → Prop) (P : BitVec 64 → SepProp) : Cuts CCut where
  lab
    | .zero => ℓ.zero | .nodigit => ℓ.nodigit | .lng => ℓ.long | .l8 => ℓ.l8 | .test => ℓ.test
  pre
    | .zero => fun s => B s ∧ ZeroP A s
    | .nodigit => fun s => B s ∧ NoDigP A s
    | .lng => fun s => B s ∧ LongP A s
    | .l8 => fun s => B s ∧ L8P A s
    | .test => fun s => B s ∧ TestP A s
  mem _ := fun s => SepProp.Satisfies (P s.regs.rsp.toBitVec)
  meas
    | .zero | .nodigit | .lng => fun _ => 4 * 2 ^ 64
    | .l8 => fun _ => 3 * 2 ^ 64
    | .test => fun s => 2 * 2 ^ 64 + dist A s

omit [XHost] in
/-- A window whose first byte is no digit: the byte of `L` there is no digit. -/
theorem nd_win {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (ho : o < L.length) (h : Win (bytesU L) o c)
    (hc : 0 < c.length) (hb : (c[0]'hc).toNat < 0x30 ∨ 0x39 < (c[0]'hc).toNat) : ¬ IsD (L[o]'ho) := by
  unfold Win at h
  have e := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_take, hc, ite_true, List.getElem?_drop, Nat.add_zero, bytesU, List.getElem?_map,
    List.getElem?_eq_getElem ho, List.getElem?_eq_getElem hc, Option.map_some, Option.some.injEq] at e
  have e2 := congrArg UInt8.toNat e
  simp only [UInt8.toNat_ofBitVec] at e2
  unfold IsD
  omega

/-! ## The regions of the second part -/

theorem r_zero (ℓ : CLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outT ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .zero := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hz, n, hn, h1, hd, hnd, hc⟩ := hpre
  xrun hk
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    rename_i h15 _
    have hn1 : n = 1 := by
      have h := congrArg BitVec.toNat h15
      rw [hc] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    subst hn1
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 1) (Nat.le_refl 1) (by omega) hd hnd (Or.inr rfl)
    have hv : val A.L 1 = 0 := by
      have h := val_succ (L := A.L) (n := 0) (by omega)
      simp only [Nat.zero_add] at h
      rw [h, hz]
      simp [val, ConLeche.Json.digitsValue]
    rw [hv] at hparse
    xend
    refine H.ret _ (H.fr s _ hB (by fr_rfl)) (Or.inl ⟨1, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩) hm
    show s.regs.rdi.toBitVec + 1#64 = A.p + BitVec.ofNat 64 1
    rw [hdi]

theorem r_nodigit (ℓ : CLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outT ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .nodigit := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hnd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r2 := H.rd s.regs.rsp.toBitVec 2 .W8 (s.regs.rdi.toBitVec + 2#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd2 : X86WP.RdOK (s.regs.rdi.toBitVec + 2#64) 1 := X86WP.RdOK.within hrA (by
    rw [hdi, show (2#64) = BitVec.ofNat 64 2 from rfl, off_toNat (by omega)]; omega)
  xrun hk
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    rename_i _ h29 hnd2 _
    obtain ⟨hm0, hz1⟩ := (low16_eq_iff h8).1 (by rw [← hax]; exact h29)
    have hnd' : ¬ IsD (A.L[2]'(by omega)) := not_isD_of_ult (by omega) hnd2
    obtain ⟨hnolf, hparse⟩ := parse_negzero (by omega) hm0 hz1 hnd'
    xend
    refine H.ret _ (H.fr s _ hB (by fr_rfl)) (Or.inl ⟨2, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩) hm
    show s.regs.rdi.toBitVec + 2#64 = A.p + BitVec.ofNat 64 2
    rw [hdi]
  ·
    rename_i hal _
    have hmin : A.L[0]'(by omega) ≠ 0x2D#8 := by
      intro hc
      have h := (low8_eq_minus_iff h8).2 hc
      rw [hax, h] at hal
      exact absurd hal (by decide)
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl))
      (Or.inr ⟨rfl, rfl, A.L[0]'(by omega), List.getElem?_eq_getElem (by omega), not_isDigit_of hnd, hmin⟩) hm

theorem r_l8 (ℓ : CLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outT ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .l8 := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h9, hd, h0, hdx, hax⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he (by omega) hd
  have r8b := H.rd s.regs.rsp.toBitVec 8 .W8 s.regs.rdx.toBitVec (by simp only [Width.bytes]; omega) hdx
  have hrd8b : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrA (by
    rw [hdx, off_toNat (by omega)]; omega)
  xrun hk
  ·
    rename_i hnd
    have hnd8 : ¬ IsD (A.L[8]'(by omega)) := not_isD_of_ult (by omega) hnd
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) (Or.inl ⟨8, val A.L 8, hdx, hax, hlt, by omega, hnolf, hparse⟩) hm
  ·
    rename_i hdig
    have hdj : IsD (A.L[8]'(by omega)) := isD_of_ult (by omega) hdig
    have hd' : ∀ i (hi : i < 9), IsD (A.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i 8 with h | h
      · exact hd i h
      · have : i = 8 := by omega
        subst this; exact hdj
    have he9 : 9 ≤ e := digits_le_lf he (by omega) hd'
    have hv9 : val A.L 9 = 10 * val A.L 8 + ((A.L[8]'(by omega)).toNat - 0x30) :=
      val_succ (n := 8) (by omega)
    xcut .test
    · refine ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, 9, by omega, by omega, ?_, hd', h0, ?_⟩
      · rw [hdx, BitVec.add_assoc]; rfl
      · rw [hv9, digit_val (by omega) hdj, hax, step_val]
    · exact hm
    · show 2 * 2 ^ 64 + dist A _ < 3 * 2 ^ 64
      simp only [dist]; omega

theorem r_test (ℓ : CLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outT ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .test := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, n, hmL, h8n, hdx, hd, h0, hax⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r0 := H.rd s.regs.rsp.toBitVec n .W8 s.regs.rdx.toBitVec (by simp only [Width.bytes]; omega) hdx
  have hdist : (s.regs.rdx.toBitVec - A.p).toNat = n := by rw [hdx]; exact off_toNat (by omega)
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrA (by rw [hdist]; omega)
  have he' : n ≤ e := digits_le_lf he (by omega) hd
  xrun hk
  ·
    xend
    exact H.fin _ s _ (Or.inl rfl) hB (by fr_rfl) hm
  ·
    rename_i hnd19 hj19
    have hnd : ¬ IsD (A.L[n]) := not_isD_of_ult hmL hnd19
    have hj19' : n ≤ 19 := by
      have hsub : (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec).toNat = n := by rw [hdi]; exact hdist
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hsub] at hj19
      exact hj19
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := n) (by omega) hmL hd hnd (Or.inl h0)
    have hlt : val A.L n < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) hj19')
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) (Or.inl ⟨n, val A.L n, hdx, hax, hlt, by omega, hnolf, hparse⟩) hm
  ·
    rename_i hdig
    have hdj : IsD (A.L[n]) := isD_of_ult hmL hdig
    have hd' : ∀ i (hi : i < n + 1), IsD (A.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i n with h | h
      · exact hd i h
      · have : i = n := by omega
        subst this; exact hdj
    have he'' : n + 1 ≤ e := digits_le_lf he (by omega) hd'
    have hel : e < A.L.length := by
      rcases Nat.lt_or_ge e A.L.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
    have h1 : s.regs.rdx.toBitVec + 1#64 = A.p + BitVec.ofNat 64 (n + 1) := by
      rw [hdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    xcut .test
    · refine ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, n + 1, by omega, by omega, h1, hd', h0, ?_⟩
      rw [digit_val hmL hdj, hax, step_val, val_succ hmL]
    · exact hm
    · show 2 * 2 ^ 64 + (A.L.length - (s.regs.rdx.toBitVec + 1#64 - A.p).toNat) <
        2 * 2 ^ 64 + (A.L.length - (s.regs.rdx.toBitVec - A.p).toNat)
      rw [h1, off_toNat (by omega), hdist]; omega

/-! ## The region of `ℓ.long`, for the separator `,"name":` and the save to `r8` -/

theorem r_long_Q8 (ℓ : CLabs) {k : Nat} (hk : XInfixAt (outT ℓ (tailQ8 ℓ)) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T)
    (hsep : ∀ (s : MachineData) (r0 : UInt64) (v : Nat), B { s with regs := { s.regs with r8 := r0 } } →
      s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 → s.regs.r8.toBitVec = BitVec.ofNat 64 v →
      NF A 8 v → Win (bytesU A.L) 8 [44, 34, 110, 97, 109, 101, 34, 58] → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! ℓ.sep) s T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .lng := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W64 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 8 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  xrun hk
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    xcut .l8
    · refine ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, by omega, hd, h0, ?_, rfl⟩
      show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
    all_goals omega
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hc := ‹wordOfBytes Width.W64 (List.take 8 (List.drop 8 A.L)) = 4189022123868430892#64›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    have wS : Win (bytesU A.L) 8 [44, 34, 110, 97, 109, 101, 34, 58] :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
    have hnd8 : ¬ IsD (A.L[8]'(by omega)) := nd_win (by omega) wS (by decide) (by decide)
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xend
    refine hsep _ s.regs.r8 (val A.L 8) (H.fr s _ hB (by fr_rfl)) ?_ rfl ⟨hlt, by omega, hnolf, hparse⟩ wS hm
    show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
    rw [hdi]

/-! ## The region of `ℓ.long`, for the separator `,"type":` and the save to `r9` -/

theorem r_long_Q9 (ℓ : CLabs) {k : Nat} (hk : XInfixAt (outT ℓ (tailQ9 ℓ)) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T)
    (hsep : ∀ (s : MachineData) (r0 : UInt64) (v : Nat), B { s with regs := { s.regs with r9 := r0 } } →
      s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 → s.regs.r9.toBitVec = BitVec.ofNat 64 v →
      NF A 8 v → Win (bytesU A.L) 8 [44, 34, 116, 121, 112, 101, 34, 58] → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! ℓ.sep) s T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .lng := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W64 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 8 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  xrun hk
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    xcut .l8
    · refine ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, by omega, hd, h0, ?_, rfl⟩
      show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
    all_goals omega
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hc := ‹wordOfBytes Width.W64 (List.take 8 (List.drop 8 A.L)) = 4189022137156379180#64›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    have wS : Win (bytesU A.L) 8 [44, 34, 116, 121, 112, 101, 34, 58] :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
    have hnd8 : ¬ IsD (A.L[8]'(by omega)) := nd_win (by omega) wS (by decide) (by decide)
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xend
    refine hsep _ s.regs.r9 (val A.L 8) (H.fr s _ hB (by fr_rfl)) ?_ rfl ⟨hlt, by omega, hnolf, hparse⟩ wS hm
    show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
    rw [hdi]

/-! ## The region of `ℓ.long`, for the separator `},"i` and the save to `r9` -/

theorem r_long_L9 (ℓ : CLabs) {k : Nat} (hk : XInfixAt (outT ℓ (tailL9 ℓ)) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T)
    (hsep : ∀ (s : MachineData) (r0 : UInt64) (v : Nat), B { s with regs := { s.regs with r9 := r0 } } →
      s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 → s.regs.r9.toBitVec = BitVec.ofNat 64 v →
      NF A 8 v → Win (bytesU A.L) 8 [125, 44, 34, 105] → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! ℓ.sep) s T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .lng := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W32 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 4 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  xrun hk
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    xcut .l8
    · refine ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, by omega, hd, h0, ?_, rfl⟩
      show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
    all_goals omega
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hc := ‹wordOfBytes Width.W32 (List.take 4 (List.drop 8 A.L)) = 1763847293#32›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    have wS : Win (bytesU A.L) 8 [125, 44, 34, 105] :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hc (by decide)
    have hnd8 : ¬ IsD (A.L[8]'(by omega)) := nd_win (by omega) wS (by decide) (by decide)
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xend
    refine hsep _ s.regs.r9 (val A.L 8) (H.fr s _ hB (by fr_rfl)) ?_ rfl ⟨hlt, by omega, hnolf, hparse⟩ wS hm
    show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
    rw [hdi]

/-! ## The region of `ℓ.long`, for the separator `},"i` and the save to `r10` -/

theorem r_long_L10 (ℓ : CLabs) {k : Nat} (hk : XInfixAt (outT ℓ (tailL10 ℓ)) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T)
    (hsep : ∀ (s : MachineData) (r0 : UInt64) (v : Nat), B { s with regs := { s.regs with r10 := r0 } } →
      s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 → s.regs.r10.toBitVec = BitVec.ofNat 64 v →
      NF A 8 v → Win (bytesU A.L) 8 [125, 44, 34, 105] → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! ℓ.sep) s T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .lng := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W32 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 4 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  xrun hk
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    xcut .l8
    · refine ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, by omega, hd, h0, ?_, rfl⟩
      show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
    all_goals omega
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hc := ‹wordOfBytes Width.W32 (List.take 4 (List.drop 8 A.L)) = 1763847293#32›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    have wS : Win (bytesU A.L) 8 [125, 44, 34, 105] :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hc (by decide)
    have hnd8 : ¬ IsD (A.L[8]'(by omega)) := nd_win (by omega) wS (by decide) (by decide)
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xend
    refine hsep _ s.regs.r10 (val A.L 8) (H.fr s _ hB (by fr_rfl)) ?_ rfl ⟨hlt, by omega, hnolf, hparse⟩ wS hm
    show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
    rw [hdi]

/-! ## The region of `ℓ.long`, for the separator `}}`, with no save -/

theorem r_long_W (ℓ : CLabs) {k : Nat} (hk : XInfixAt (outT ℓ (tailW ℓ)) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T)
    (hsep : ∀ (s : MachineData) (v : Nat), B s →
      s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 → s.regs.rax.toBitVec = BitVec.ofNat 64 v →
      NF A 8 v → Win (bytesU A.L) 8 [125, 125] → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! ℓ.sep) s T) :
    (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .lng := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W16 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 2 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  xrun hk
  ·
    xend
    exact H.fin _ s _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hB (by fr_rfl) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    xcut .l8
    · refine ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, by omega, hd, h0, ?_, rfl⟩
      show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
    all_goals omega
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hc := ‹wordOfBytes Width.W16 (List.take 2 (List.drop 8 A.L)) = 32125#16›
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    try rw [← Swar.fold.eq_1, hbig]
    have wS : Win (bytesU A.L) 8 [125, 125] :=
      win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc (by decide)
    have hnd8 : ¬ IsD (A.L[8]'(by omega)) := nd_win (by omega) wS (by decide) (by decide)
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xend
    refine hsep _ (val A.L 8) (H.fr s _ hB (by fr_rfl)) ?_ rfl ⟨hlt, by omega, hnolf, hparse⟩ wS hm
    show s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8
    rw [hdi]

/-! ## The runs of the second part -/

/-- A fragment `B` placed in the middle of a placed `P ++ B ++ S`. -/
theorem xinfix_mid {Pr Bm Sf : Program} {k : Nat} (h : XInfixAt (Pr ++ Bm ++ Sf) k) : XInfixAt Bm (k + Pr.length) :=
  (XInfixAt.append_left h).append_right

/-- From the three entries of the second part, every run reaches `T`, given the region of `ℓ.long`. -/
theorem copy_runs (ℓ : CLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outT ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : CopyH ℓ A B P T)
    (hlong : (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .lng) :
    (∀ s, B s → ZeroP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.zero) s T) ∧
    (∀ s, B s → NoDigP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.nodigit) s T) ∧
    (∀ s, B s → LongP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.long) s T) := by
  have hR : ∀ i, (ccuts ℓ A B P).Region (fun st => Runs st.pc st.data T) i := fun
    | .zero => r_zero ℓ tl hk A B P H
    | .nodigit => r_nodigit ℓ tl hk A B P H
    | .lng => hlong
    | .l8 => r_l8 ℓ tl hk A B P H
    | .test => r_test ℓ tl hk A B P H
  have run : ∀ i (s : MachineData), (ccuts ℓ A B P).pre i s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
      Runs ((ccuts ℓ A B P).addr i) s T := fun i s hp hm =>
    runs_trans ((ccuts ℓ A B P).runs_at hR i hp hm) (fun st h => h)
  exact ⟨fun s hB hP hm => run .zero s ⟨hB, hP⟩ hm, fun s hB hP hm => run .nodigit s ⟨hB, hP⟩ hm,
    fun s hB hP hm => run .lng s ⟨hB, hP⟩ hm⟩

/-! ## The head -/

/-- **The head**, followed by any program `rest`: from the field `A` at `rdi`, the jumps to `ℓ.long`,
`ℓ.nodigit`, `ℓ.zero` with their cut facts, or a number of one to seven digits at the end of the head. -/
theorem head_wpS (ℓ : CLabs) (A : LineArgs) {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (hdi : s.regs.rdi.toBitVec = A.p) (hinv : LineInv A.L) (hrA : X86WP.RdOK A.p A.L.length)
    (hr : X86WP.MemRd M s.regs.rdi.toBitVec .W64 (wordOfBytes .W64 (A.L.take 8)))
    (hlong : ∀ s', Fr s s' → LongP A s' → ExitS E (Kraken.Labels.label! ℓ.long) s' M)
    (hnd : ∀ s', Fr s s' → NoDigP A s' → ExitS E (Kraken.Labels.label! ℓ.nodigit) s' M)
    (hz : ∀ s', Fr s s' → ZeroP A s' → ExitS E (Kraken.Labels.label! ℓ.zero) s' M)
    (hfall : ∀ s', Fr s s' → NatRes A s'.regs.rax.toBitVec s'.regs.rdx.toBitVec → wpS rest Q E s' M) :
    wpS (headT ℓ ++ rest) Q E s M := by
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ A.L.length := by omega
  have hrd1 : X86WP.RdOK s.regs.rdi.toBitVec 8 := X86WP.RdOK.within hrA (by rw [hdi]; simp; omega)
  simp only [headT, List.cons_append, List.nil_append]
  xstep 8
  rw [show wordOfBytes Width.W64 (List.take 8 A.L) ^^^ 3472328296227680304#64 = xw A.L from rfl, ← mk.eq_1]
  xstep 9
  ·
    rename_i hmz
    exact hlong _ (by fr_rfl) ⟨hdi, hinv, hrA, h8, rfl, (mk_eq_zero_iff h8).1 hmz⟩
  ·
    rename_i hm0 _ _ h7
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hn0 : n = 0 := (pos_zero (pos_bswap_mk h8 hn hd hnd')).1 h7
    subst hn0
    exact hnd _ (by fr_rfl) ⟨hdi, hinv, hrA, h8, rfl, hnd'⟩
  ·
    rename_i hm0 _ _ h7 _ hz0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd'
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    exact hz _ (by fr_rfl) ⟨hdi, hinv, hrA, h8, (low8_eq_zero_iff h8).1 hz0, n, hn, hn1, hd, hnd', zero32 hp hn⟩
  ·
    rename_i hm0 _ _ h7 _ hz0 _ _
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd'
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    have h0 : A.L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [(low8_eq_zero_iff h8).2 h] at hz0
      exact absurd hz0 (by decide)
    generalize BitVec.setWidth 32 (63#64 - (X86WP.bswap64 (mk A.L)).clz) ^^^ 63#32 = E0 at hp h7 ⊢
    rw [advance8 hp hn]
    xstep 3
    rw [shift_count8 hp hn1 hn]
    xstep 11
    rw [← Swar.fold.eq_1, fold_short h8 hn1 hn hd]
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := n) hn1 (by omega) hd hnd' (Or.inl h0)
    have hlt : val A.L n < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    refine hfall _ (by fr_rfl) ⟨n, val A.L n, ?_, rfl, hlt, by omega, hnolf, hparse⟩
    show s.regs.rdi.toBitVec + BitVec.ofNat 64 n = A.p + BitVec.ofNat 64 n
    rw [hdi]
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd'

end ConLecheX86.Hand.Prove.F1.PsLinesCopy
