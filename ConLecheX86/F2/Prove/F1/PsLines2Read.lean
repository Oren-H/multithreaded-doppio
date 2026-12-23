import ConLecheX86.Hand.Prove.F1.PsLinesCopy
import ConLecheX86.F2.Prove.F1.PsLines2Tab
import ConLecheX86.F2.Prove.F1.PsLines2Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (dist parse_pos entry_n val_lt val_succ digits_le_lf isD_of_ult not_isD_of_ult digit_val
  step_val)
open ConLecheX86.Hand.Prove.F1.PsLinesCopy (CLabs jl headT Fr ZeroP LongP NoDigP)

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The label names of one site. -/
structure RLabs where
  zero : String
  eight : String
  more : String
  ret : String

/-- The old copy's names for the head: "no digit" is `ps_lines__gen`. -/
def RLabs.cl (ℓ : RLabs) : CLabs :=
  { zero := ℓ.zero, nodigit := "ps_lines__gen", long := ℓ.eight, l8 := "", body := "", test := "", none := "",
    ret := ℓ.ret, sep := "" }

def RLabs.of (n : String) : RLabs :=
  { zero := "ps_lines__" ++ n ++ "_zero", eight := "ps_lines__" ++ n ++ "_eight", more := "ps_lines__" ++ n ++ "_more",
    ret := "ps_lines__" ++ n ++ "_val" }

/-- A leading `0`: the number `0` when one digit was seen. -/
def rZero (ℓ : RLabs) : Program := ⸨prog|
❰ℓ.zero❱:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ❰jl ℓ.ret❱⸩

/-- Eight digits, the first no `0`, folded into `rax`; `rdx` at the ninth byte. -/
def rEight (ℓ : RLabs) : Program := ⸨prog|
❰ℓ.eight❱:
  testb %al, %al
  je ps_lines__gen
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

/-- The byte that must follow is there: a comma (the argument), a brace (the function). -/
def rComma (ℓ : RLabs) : Program := ⸨prog|
  cmpb $44, (%rdx)
  je ❰ℓ.ret❱⸩
def rBrace (ℓ : RLabs) : Program := ⸨prog|
  cmpb $125, (%rdx)
  je ❰ℓ.ret❱⸩

/-- The ninth byte: no digit ends the number. -/
def rNinth (ℓ : RLabs) : Program := ⸨prog|
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ❰ℓ.ret❱⸩

/-- One more digit, and the byte behind it. -/
def rMore (ℓ : RLabs) : Program := ⸨prog|
❰ℓ.more❱:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ❰ℓ.more❱
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ❰jl ℓ.ret❱⸩

/-- The second part of a site; `tl`: nothing, `rComma ℓ` or `rBrace ℓ`. -/
def outR (ℓ : RLabs) (tl : Program) : Program := rZero ℓ ++ (rEight ℓ ++ (tl ++ rNinth ℓ)) ++ rMore ℓ

/-! ## The sites' blocks are these -/

theorem arg_out : c_arg_rd_zero ++ c_arg_rd_eight ++ c_arg_rd_more = outR (.of "arg_rd") (rComma (.of "arg_rd")) := by rfl
theorem fn_out : c_fn_rd_zero ++ c_fn_rd_eight ++ c_fn_rd_more = outR (.of "fn_rd") (rBrace (.of "fn_rd")) := by rfl
theorem app_ierd_out : c_app_ierd_zero ++ c_app_ierd_eight ++ c_app_ierd_more = outR (.of "app_ierd") [] := by rfl
theorem lam_ierd_out : c_lam_ierd_zero ++ c_lam_ierd_eight ++ c_lam_ierd_more = outR (.of "lam_ierd") [] := by rfl
theorem lam_brd_out : c_lam_brd_zero ++ c_lam_brd_eight ++ c_lam_brd_more = outR (.of "lam_brd") [] := by rfl
theorem lam_ty_rd_out : c_lam_ty_rd_zero ++ c_lam_ty_rd_eight ++ c_lam_ty_rd_more = outR (.of "lam_ty_rd") [] := by rfl
theorem pi_brd_out : c_pi_brd_zero ++ c_pi_brd_eight ++ c_pi_brd_more = outR (.of "pi_brd") [] := by rfl
theorem pi_ierd_out : c_pi_ierd_zero ++ c_pi_ierd_eight ++ c_pi_ierd_more = outR (.of "pi_ierd") [] := by rfl
theorem pi_ty_rd_out : c_pi_ty_rd_zero ++ c_pi_ty_rd_eight ++ c_pi_ty_rd_more = outR (.of "pi_ty_rd") [] := by rfl
theorem nn_i_out : c_nn_i_zero ++ c_nn_i_eight ++ c_nn_i_more = outR (.of "nn_i") [] := by rfl
theorem nm_rd_out : c_nm_rd_zero ++ c_nm_rd_eight ++ c_nm_rd_more = outR (.of "nm_rd") [] := by rfl
theorem ns_rd_out : c_ns_rd_zero ++ c_ns_rd_eight ++ c_ns_rd_more = outR (.of "ns_rd") [] := by rfl
theorem nn_rd_out : c_nn_rd_zero ++ c_nn_rd_eight ++ c_nn_rd_more = outR (.of "nn_rd") [] := by rfl
theorem cn_rd_out : c_cn_rd_zero ++ c_cn_rd_eight ++ c_cn_rd_more = outR (.of "cn_rd") [] := by rfl
theorem cl_rd_out : c_cl_rd_zero ++ c_cl_rd_eight ++ c_cl_rd_more = outR (.of "cl_rd") [] := by rfl

variable [XHost]

/-- What the reader gives: `n` digits at the field, which are the number `v`; `rdx` behind them, `rax = v`. -/
def NumRes (A : LineArgs) (rax rdx : BitVec 64) : Prop :=
  ∃ n v, rdx = A.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 v ∧ v < 10 ^ 19 ∧ n ≤ A.L.length ∧ NumAt A.L n v

omit [XHost] in
/-- The digits up to a byte that is none, without a leading zero but for `0` itself. -/
theorem NumAt.of_digits {L : List (BitVec 8)} {n : Nat} (hn1 : 1 ≤ n) (hn : n < L.length)
    (hd : ∀ i (hi : i < n), IsD (L[i]'(by omega))) (hnd : ¬ IsD L[n]) (h0 : L[0]'(by omega) ≠ 0x30#8 ∨ n = 1) :
    NumAt L n (val L n) := by
  obtain ⟨hnolf, hparse⟩ := parse_pos hn1 hn hd hnd h0
  refine NumAt.of_parse hparse (by omega) hnolf ?_
  rw [List.getElem?_eq_getElem (by omega)]
  intro e
  have h := hd 0 (by omega)
  rw [Option.some.inj e] at h
  exact absurd h.1 (by decide)

/-- At `more`: the digits up to byte `m`, that digit in `rcx`, the value of the ones before it in `rax`. -/
def MoreP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ m, ∃ _ : m < A.L.length, 8 ≤ m ∧ s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 m ∧
      (∀ i (hi : i < m + 1), IsD (A.L[i]'(by omega))) ∧ A.L[0]'(by omega) ≠ 0x30#8 ∧
      s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L m) ∧
      s.regs.rcx.toBitVec =
        BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((A.L.drop m).take 1)) - 48#32)

/-- What a site gives: its own facts `B`, kept by every state that keeps the registers of `Fr`; the bytes readable in
`P r` (`r` the state's `rsp`); the runs from its join, with a number, and from `ps_lines__gen`. -/
structure ReadH (ℓ : RLabs) (A : LineArgs) (B : MachineData → Prop) (P : BitVec 64 → SepProp)
    (T : MachineState → Prop) : Prop where
  fr : ∀ s s', B s → Fr s s' → B s'
  rd : ∀ (r : BitVec 64) (i : Nat) (w : Width) (addr : BitVec 64), i + w.bytes ≤ A.L.length →
    addr = A.p + BitVec.ofNat 64 i →
    X86WP.MemRd (SepProp.Satisfies (P r)) addr w (wordOfBytes w ((A.L.drop i).take w.bytes))
  ret : ∀ s, B s → NumRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec →
    SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.ret) s T
  gen : ∀ s, B s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__gen") s T

inductive RCut where
  | zero | eight | more

/-- The cut table of the second part. The loop at `more` falls by the bytes left. -/
def rcuts (ℓ : RLabs) (A : LineArgs) (B : MachineData → Prop) (P : BitVec 64 → SepProp) : Cuts RCut where
  lab
    | .zero => ℓ.zero | .eight => ℓ.eight | .more => ℓ.more
  pre
    | .zero => fun s => B s ∧ ZeroP A s
    | .eight => fun s => B s ∧ LongP A s
    | .more => fun s => B s ∧ MoreP A s
  mem _ := fun s => SepProp.Satisfies (P s.regs.rsp.toBitVec)
  meas
    | .zero | .eight => fun _ => 4 * 2 ^ 64
    | .more => fun s => 2 * 2 ^ 64 + dist A s

theorem rr_zero (ℓ : RLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outR ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : ReadH ℓ A B P T) :
    (rcuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .zero := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hz, n, hn, h1, hd, hnd, hc⟩ := hpre
  xrun hk
  ·
    xend
    exact H.gen _ (H.fr s _ hB (by fr_rfl)) hm
  ·
    rename_i h15 _
    have hn1 : n = 1 := by
      have h := congrArg BitVec.toNat h15
      rw [hc] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    subst hn1
    have hparse := NumAt.of_digits (n := 1) (Nat.le_refl 1) (by omega) hd hnd (Or.inr rfl)
    have hv : val A.L 1 = 0 := by
      have h := val_succ (L := A.L) (n := 0) (by omega)
      simp only [Nat.zero_add] at h
      rw [h, hz]
      simp [val, ConLeche.Json.digitsValue]
    rw [hv] at hparse
    xend
    refine H.ret _ (H.fr s _ hB (by fr_rfl)) ⟨1, 0, ?_, rfl, by decide, by omega, hparse⟩ hm
    show s.regs.rdi.toBitVec + 1#64 = A.p + BitVec.ofNat 64 1
    rw [hdi]

theorem rr_more (ℓ : RLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outR ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : ReadH ℓ A B P T) :
    (rcuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .more := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, j, hmL, h8m, hdx, hd, h0, hax, hcx⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have hme : j + 1 ≤ e := digits_le_lf he (by omega) hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have hm1 : j + 1 < A.L.length := by omega
  have h1 : s.regs.rdx.toBitVec + 1#64 = A.p + BitVec.ofNat 64 (j + 1) := by
    rw [hdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have r0 := H.rd s.regs.rsp.toBitVec (j + 1) .W8 (s.regs.rdx.toBitVec + 1#64) (by simp only [Width.bytes]; omega) h1
  have hdist0 : (s.regs.rdx.toBitVec - A.p).toNat = j := by rw [hdx]; exact off_toNat (by omega)
  have hdist : (s.regs.rdx.toBitVec + 1#64 - A.p).toNat = j + 1 := by rw [h1]; exact off_toNat (by omega)
  have hrd : X86WP.RdOK (s.regs.rdx.toBitVec + 1#64) 1 := X86WP.RdOK.within hrA (by rw [hdist]; omega)
  have hval : s.regs.rcx.toBitVec + (s.regs.rax.toBitVec + s.regs.rax.toBitVec * 4#64) * 2#64 =
      BitVec.ofNat 64 (val A.L (j + 1)) := by
    rw [hcx, digit_val hmL (hd j (by omega)), hax, step_val, val_succ hmL]
  xrun hk
  ·
    rename_i hdig
    have hdj : IsD (A.L[j + 1]) := isD_of_ult hm1 hdig
    have hd' : ∀ i (hi : i < j + 1 + 1), IsD (A.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact hd i h
      · have : i = j + 1 := by omega
        subst this; exact hdj
    xcut .more
    · exact ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, j + 1, hm1, by omega, h1, hd', h0, hval, rfl⟩
    · exact hm
    · show 2 * 2 ^ 64 + (A.L.length - (s.regs.rdx.toBitVec + 1#64 - A.p).toNat) <
        2 * 2 ^ 64 + (A.L.length - (s.regs.rdx.toBitVec - A.p).toNat)
      rw [hdist, hdist0]; omega
  ·
    xend
    exact H.gen _ (H.fr s _ hB (by fr_rfl)) hm
  ·
    rename_i hnd19 hj19
    have hnd : ¬ IsD (A.L[j + 1]) := not_isD_of_ult hm1 hnd19
    have hj19' : j + 1 ≤ 19 := by
      have hsub : (s.regs.rdx.toBitVec + 1#64 - s.regs.rdi.toBitVec).toNat = j + 1 := by rw [hdi]; exact hdist
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hsub] at hj19
      exact hj19
    have hparse := NumAt.of_digits (n := j + 1) (by omega) hm1 hd hnd (Or.inl h0)
    have hlt : val A.L (j + 1) < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) hj19')
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) ⟨j + 1, val A.L (j + 1), h1, hval, hlt, by omega, hparse⟩ hm

theorem rr_eight (ℓ : RLabs) {k : Nat} (hk : XInfixAt (outR ℓ []) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : ReadH ℓ A B P T) :
    (rcuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .eight := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have h9 : 8 < A.L.length := by omega
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W8 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 1 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  have hdx8 : s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8 := by rw [hdi]
  have h0 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false → A.L[0]'(by omega) ≠ 0x30#8 := by
    intro hz h
    rw [hax, (low8_eq_zero_iff h8).2 h] at hz
    exact absurd hz (by decide)
  have fin : A.L[0]'(by omega) ≠ 0x30#8 → ¬ IsD (A.L[8]'h9) → ∀ s' : MachineData,
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) → s'.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 →
      NumRes A s'.regs.rax.toBitVec s'.regs.rdx.toBitVec := by
    intro h0 hnd8 s' ha' hd'
    have hparse := NumAt.of_digits (n := 8) (by omega) h9 hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨8, val A.L 8, hd', ha', hlt, by omega, hparse⟩
  xrun hk
  ·
    xend
    exact H.gen _ (H.fr s _ hB (by fr_rfl)) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hnd := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((A.L.drop 8).take 1)) - 48#32) = true›
    try rw [← Swar.fold.eq_1, hbig]
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) (fin (h0 hz) (not_isD_of_ult h9 hnd) _ rfl hdx8) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hdig := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((A.L.drop 8).take 1)) - 48#32) = false›
    have hdj : IsD (A.L[8]'h9) := isD_of_ult h9 hdig
    have hd' : ∀ i (hi : i < 8 + 1), IsD (A.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i 8 with h | h
      · exact hd i h
      · have : i = 8 := by omega
        subst this; exact hdj
    try rw [← Swar.fold.eq_1, hbig]
    xcut .more
    · exact ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, 8, h9, by omega, hdx8, hd', h0 hz, rfl, rfl⟩
    · exact hm
    all_goals (simp only [dist]; omega)

theorem rr_eight_comma (ℓ : RLabs) {k : Nat} (hk : XInfixAt (outR ℓ (rComma ℓ)) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : ReadH ℓ A B P T) :
    (rcuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .eight := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have h9 : 8 < A.L.length := by omega
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W8 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 1 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  have hdx8 : s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8 := by rw [hdi]
  have h0 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false → A.L[0]'(by omega) ≠ 0x30#8 := by
    intro hz h
    rw [hax, (low8_eq_zero_iff h8).2 h] at hz
    exact absurd hz (by decide)
  have fin : A.L[0]'(by omega) ≠ 0x30#8 → ¬ IsD (A.L[8]'h9) → ∀ s' : MachineData,
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) → s'.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 →
      NumRes A s'.regs.rax.toBitVec s'.regs.rdx.toBitVec := by
    intro h0 hnd8 s' ha' hd'
    have hparse := NumAt.of_digits (n := 8) (by omega) h9 hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨8, val A.L 8, hd', ha', hlt, by omega, hparse⟩
  xrun hk
  ·
    xend
    exact H.gen _ (H.fr s _ hB (by fr_rfl)) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hc := ‹wordOfBytes Width.W8 (List.take 1 (List.drop 8 A.L)) = 44#8›
    have hnd8 : ¬ IsD (A.L[8]'h9) := by
      have h := congrArg BitVec.toNat hc
      rw [take1_of_lt h9, wob8_toNat] at h
      have h' : (A.L[8]'h9).toNat = 44 := h.trans (by decide)
      unfold IsD
      omega
    try rw [← Swar.fold.eq_1, hbig]
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) (fin (h0 hz) hnd8 _ rfl hdx8) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hnd := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((A.L.drop 8).take 1)) - 48#32) = true›
    try rw [← Swar.fold.eq_1, hbig]
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) (fin (h0 hz) (not_isD_of_ult h9 hnd) _ rfl hdx8) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hdig := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((A.L.drop 8).take 1)) - 48#32) = false›
    have hdj : IsD (A.L[8]'h9) := isD_of_ult h9 hdig
    have hd' : ∀ i (hi : i < 8 + 1), IsD (A.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i 8 with h | h
      · exact hd i h
      · have : i = 8 := by omega
        subst this; exact hdj
    try rw [← Swar.fold.eq_1, hbig]
    xcut .more
    · exact ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, 8, h9, by omega, hdx8, hd', h0 hz, rfl, rfl⟩
    · exact hm
    all_goals (simp only [dist]; omega)

theorem rr_eight_brace (ℓ : RLabs) {k : Nat} (hk : XInfixAt (outR ℓ (rBrace ℓ)) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : ReadH ℓ A B P T) :
    (rcuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .eight := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < A.L.length := by
    rcases Nat.lt_or_ge e A.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have h9 : 8 < A.L.length := by omega
  have r8 := H.rd s.regs.rsp.toBitVec 8 .W8 (s.regs.rdi.toBitVec + 8#64) (by simp only [Width.bytes]; omega) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 1 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) := by
    rw [hax]; exact fold_eight h8 hd
  have hdx8 : s.regs.rdi.toBitVec + 8#64 = A.p + BitVec.ofNat 64 8 := by rw [hdi]
  have h0 : (BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false → A.L[0]'(by omega) ≠ 0x30#8 := by
    intro hz h
    rw [hax, (low8_eq_zero_iff h8).2 h] at hz
    exact absurd hz (by decide)
  have fin : A.L[0]'(by omega) ≠ 0x30#8 → ¬ IsD (A.L[8]'h9) → ∀ s' : MachineData,
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L 8) → s'.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 8 →
      NumRes A s'.regs.rax.toBitVec s'.regs.rdx.toBitVec := by
    intro h0 hnd8 s' ha' hd'
    have hparse := NumAt.of_digits (n := 8) (by omega) h9 hd hnd8 (Or.inl h0)
    have hlt : val A.L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨8, val A.L 8, hd', ha', hlt, by omega, hparse⟩
  xrun hk
  ·
    xend
    exact H.gen _ (H.fr s _ hB (by fr_rfl)) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hc := ‹wordOfBytes Width.W8 (List.take 1 (List.drop 8 A.L)) = 125#8›
    have hnd8 : ¬ IsD (A.L[8]'h9) := by
      have h := congrArg BitVec.toNat hc
      rw [take1_of_lt h9, wob8_toNat] at h
      have h' : (A.L[8]'h9).toNat = 125 := h.trans (by decide)
      unfold IsD
      omega
    try rw [← Swar.fold.eq_1, hbig]
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) (fin (h0 hz) hnd8 _ rfl hdx8) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hnd := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((A.L.drop 8).take 1)) - 48#32) = true›
    try rw [← Swar.fold.eq_1, hbig]
    xend
    exact H.ret _ (H.fr s _ hB (by fr_rfl)) (fin (h0 hz) (not_isD_of_ult h9 hnd) _ rfl hdx8) hm
  ·
    have hz := ‹(BitVec.setWidth 8 s.regs.rax.toBitVec == 0#8) = false›
    have hdig := ‹(9#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((A.L.drop 8).take 1)) - 48#32) = false›
    have hdj : IsD (A.L[8]'h9) := isD_of_ult h9 hdig
    have hd' : ∀ i (hi : i < 8 + 1), IsD (A.L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i 8 with h | h
      · exact hd i h
      · have : i = 8 := by omega
        subst this; exact hdj
    try rw [← Swar.fold.eq_1, hbig]
    xcut .more
    · exact ⟨H.fr s _ hB (by fr_rfl), hdi, hinv, hrA, 8, h9, by omega, hdx8, hd', h0 hz, rfl, rfl⟩
    · exact hm
    all_goals (simp only [dist]; omega)

/-- **The runs of the second part**: from `zero` and `eight`, given the region of `eight` for the site's form. -/
theorem read_runs (ℓ : RLabs) (tl : Program) {k : Nat} (hk : XInfixAt (outR ℓ tl) k) (A : LineArgs)
    (B : MachineData → Prop) (P : BitVec 64 → SepProp) {T : MachineState → Prop} (H : ReadH ℓ A B P T)
    (h8 : (rcuts ℓ A B P).Region (fun st => Runs st.pc st.data T) .eight) :
    (∀ s, B s → ZeroP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.zero) s T) ∧
    (∀ s, B s → LongP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.eight) s T) := by
  have hR : ∀ i, (rcuts ℓ A B P).Region (fun st => Runs st.pc st.data T) i := fun
    | .zero => rr_zero ℓ tl hk A B P H
    | .eight => h8
    | .more => rr_more ℓ tl hk A B P H
  have run : ∀ i (s : MachineData), (rcuts ℓ A B P).pre i s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem →
      Runs ((rcuts ℓ A B P).addr i) s T := fun i s hp hm =>
    runs_trans ((rcuts ℓ A B P).runs_at hR i hp hm) (fun st h => h)
  exact ⟨fun s hB hP hm => run .zero s ⟨hB, hP⟩ hm, fun s hB hP hm => run .eight s ⟨hB, hP⟩ hm⟩

/-- **The head**, followed by any program `rest` (the old copy's `head_wpS` with the digits kept): from the field `A` at `rdi`, the jumps to `ℓ.long`,
`ℓ.nodigit`, `ℓ.zero` with their cut facts, or a number of one to seven digits at the end of the head. -/
theorem head_wpS (ℓ : CLabs) (A : LineArgs) {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (hdi : s.regs.rdi.toBitVec = A.p) (hinv : LineInv A.L) (hrA : X86WP.RdOK A.p A.L.length)
    (hr : X86WP.MemRd M s.regs.rdi.toBitVec .W64 (wordOfBytes .W64 (A.L.take 8)))
    (hlong : ∀ s', Fr s s' → LongP A s' → ExitS E (Kraken.Labels.label! ℓ.long) s' M)
    (hnd : ∀ s', Fr s s' → NoDigP A s' → ExitS E (Kraken.Labels.label! ℓ.nodigit) s' M)
    (hz : ∀ s', Fr s s' → ZeroP A s' → ExitS E (Kraken.Labels.label! ℓ.zero) s' M)
    (hfall : ∀ s', Fr s s' → NumRes A s'.regs.rax.toBitVec s'.regs.rdx.toBitVec → wpS rest Q E s' M) :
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
    have hparse := NumAt.of_digits (n := n) hn1 (by omega) hd hnd' (Or.inl h0)
    have hlt : val A.L n < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    refine hfall _ (by fr_rfl) ⟨n, val A.L n, ?_, rfl, hlt, by omega, hparse⟩
    show s.regs.rdi.toBitVec + BitVec.ofNat 64 n = A.p + BitVec.ofNat 64 n
    rw [hdi]
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd'

/-- **The head at a site**, followed by any program `rest`: its jumps run on by `read_runs` or `ps_lines__gen`; a number of one
to seven digits is at the end of the head. `hE`: how the site ends in a run. -/
theorem read_head (ℓ : RLabs) (A : LineArgs) {B : MachineData → Prop} {P : BitVec 64 → SepProp} {T : MachineState → Prop}
    (H : ReadH ℓ A B P T)
    (hC : (∀ s, B s → ZeroP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.zero) s T) ∧
      (∀ s, B s → LongP A s → SepProp.Satisfies (P s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! ℓ.eight) s T))
    {rest : Program} {Q : MachineData → Prop} {s : MachineData} (hB : B s)
    (hdi : s.regs.rdi.toBitVec = A.p) (hinv : LineInv A.L) (hrA : X86WP.RdOK A.p A.L.length)
    (hfall : ∀ s', Fr s s' → B s' → NumRes A s'.regs.rax.toBitVec s'.regs.rdx.toBitVec →
      wpS rest Q (fun a s' => Runs a s' T) s' (SepProp.Satisfies (P s.regs.rsp.toBitVec))) :
    wpS (headT ℓ.cl ++ rest) Q (fun a s' => Runs a s' T) s (SepProp.Satisfies (P s.regs.rsp.toBitVec)) := by
  have h8 : 0 + Width.W64.bytes ≤ A.L.length := by
    obtain ⟨⟨e, he, hlen⟩, -⟩ := hinv
    simp only [Width.bytes]; omega
  refine head_wpS ℓ.cl A hdi hinv hrA ?_ ?_ ?_ ?_ (fun s' hf hN => hfall s' hf (H.fr s s' hB hf) hN)
  · exact H.rd _ 0 .W64 _ h8 (by rw [hdi]; simp)
  · intro s' hf hP
    exact exit_runs fun m hm => hC.2 _ (H.fr s _ hB hf) hP (by
      show SepProp.Satisfies (P s'.regs.rsp.toBitVec) m
      rw [hf.2.1]; exact hm)
  · intro s' hf _
    exact exit_runs fun m hm => H.gen _ (H.fr s _ hB hf) (by
      show SepProp.Satisfies (P s'.regs.rsp.toBitVec) m
      rw [hf.2.1]; exact hm)
  · intro s' hf hP
    exact exit_runs fun m hm => hC.1 _ (H.fr s _ hB hf) hP (by
      show SepProp.Satisfies (P s'.regs.rsp.toBitVec) m
      rw [hf.2.1]; exact hm)

end ConLecheX86.F2.Prove.F1.PsLines2
