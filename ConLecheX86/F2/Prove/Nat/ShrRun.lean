import ConLecheX86.Prove.Nat.Shr
import ConLecheX86.F2.Prove.Nat.FourBits
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Nat.ShrRun

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Shr ConLecheX86.F2.Pilot ConLecheX86.F2.Prove.Nat.FourBits
open X86WP (XHost XInfixAt)

/-! ## The code -/

/-- `nat_shr:` (23 instructions). -/
def b0 : Program := ⸨prog|
nat_shr:
  cmpq %rsi, %r8
  jb nat_shr__nofit
  movq %rdx, %r9
  shrq $6, %r9
  cmpq %rsi, %r9
  jae nat_shr__zero
  movq %rcx, %r10
  leaq (%rdi,%r9,8), %rdi
  subq %r9, %rsi
  movl %edx, %ecx
  andl $63, %ecx
  je nat_shr__k0
  negl %ecx
  movl $1, %r11d
  shlq %cl, %r11
  movq (%rdi), %rax
  mulq %r11
  movq %rdx, %r8
  xorl %r9d, %r9d
  decq %rsi
  movq %rsi, %rcx
  subq $3, %rcx
  jbe nat_shr__loop⸩

/-- `nat_shr__four:` (23 instructions). -/
def b1 : Program := ⸨prog|
nat_shr__four:
  movq 8(%rdi,%r9,8), %rax
  mulq %r11
  orq %r8, %rax
  movq %rax, (%r10,%r9,8)
  movq %rdx, %r8
  movq 16(%rdi,%r9,8), %rax
  mulq %r11
  orq %r8, %rax
  movq %rax, 8(%r10,%r9,8)
  movq %rdx, %r8
  movq 24(%rdi,%r9,8), %rax
  mulq %r11
  orq %r8, %rax
  movq %rax, 16(%r10,%r9,8)
  movq %rdx, %r8
  movq 32(%rdi,%r9,8), %rax
  mulq %r11
  orq %r8, %rax
  movq %rax, 24(%r10,%r9,8)
  movq %rdx, %r8
  addq $4, %r9
  cmpq %rcx, %r9
  jb nat_shr__four⸩

/-- `nat_shr__loop:` (9 instructions). -/
def b2 : Program := ⸨prog|
nat_shr__loop:
  cmpq %rsi, %r9
  jae nat_shr__top
  movq 8(%rdi,%r9,8), %rax
  mulq %r11
  orq %r8, %rax
  movq %rax, (%r10,%r9,8)
  movq %rdx, %r8
  incq %r9
  jmp nat_shr__loop⸩

/-- `nat_shr__top:` (3 instructions). -/
def b3 : Program := ⸨prog|
nat_shr__top:
  movq %r8, (%r10,%rsi,8)
  incq %rsi
  jmp nat_shr__strip⸩

/-- `nat_shr__k0:` (4 instructions). -/
def b4 : Program := ⸨prog|
nat_shr__k0:
  xorl %r9d, %r9d
  movq %rsi, %rcx
  subq $3, %rcx
  jbe nat_shr__k0_loop⸩

/-- `nat_shr__k0_four:` (11 instructions). -/
def b5 : Program := ⸨prog|
nat_shr__k0_four:
  movq (%rdi,%r9,8), %rax
  movq %rax, (%r10,%r9,8)
  movq 8(%rdi,%r9,8), %rax
  movq %rax, 8(%r10,%r9,8)
  movq 16(%rdi,%r9,8), %rax
  movq %rax, 16(%r10,%r9,8)
  movq 24(%rdi,%r9,8), %rax
  movq %rax, 24(%r10,%r9,8)
  addq $4, %r9
  cmpq %rcx, %r9
  jb nat_shr__k0_four⸩

/-- `nat_shr__k0_loop:` (6 instructions). -/
def b6 : Program := ⸨prog|
nat_shr__k0_loop:
  cmpq %rsi, %r9
  jae nat_shr__strip
  movq (%rdi,%r9,8), %rax
  movq %rax, (%r10,%r9,8)
  incq %r9
  jmp nat_shr__k0_loop⸩

/-- `nat_shr__strip:` (1 instruction). -/
def b7 : Program := ⸨prog|
nat_shr__strip:
  movq %rsi, %rax⸩

/-- `nat_shr__strip_loop:` (6 instructions). -/
def b8 : Program := ⸨prog|
nat_shr__strip_loop:
  testq %rax, %rax
  je nat_shr__done
  cmpq $0, -8(%r10,%rax,8)
  jne nat_shr__done
  decq %rax
  jmp nat_shr__strip_loop⸩

/-- `nat_shr__done:` (1 instruction). -/
def b9 : Program := ⸨prog|
nat_shr__done:
  retq⸩

/-- `nat_shr__zero:` (2 instructions). -/
def b10 : Program := ⸨prog|
nat_shr__zero:
  xorl %eax, %eax
  retq⸩

/-- `nat_shr__nofit:` (2 instructions). -/
def b11 : Program := ⸨prog|
nat_shr__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

/-! ## The words -/

theorem shrWords_four (L : List (BitVec 64)) (k i : Nat) :
    shrWords L k (i + 4) = shrWords L k i ++ [shrWord L k i, shrWord L k (i + 1), shrWord L k (i + 2), shrWord L k (i + 3)] := by
  rw [shrWords_succ, shrWords_succ, shrWords_succ, shrWords_succ]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem add40 (a : BitVec 64) : a + 32#64 + 8#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl

/-- A read-only word array around the five cells at `j`. -/
theorem wordsRO_five (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat + 5 ≤ ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ᵣ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄ᵣ ws.getD (j.toNat + 1) 0#64) ∗
        ((a + j * 8#64 + 16#64) ↦₆₄ᵣ ws.getD (j.toNat + 2) 0#64) ∗ ((a + j * 8#64 + 24#64) ↦₆₄ᵣ ws.getD (j.toNat + 3) 0#64) ∗
        ((a + j * 8#64 + 32#64) ↦₆₄ᵣ ws.getD (j.toNat + 4) 0#64) ∗ ((a + j * 8#64 + 40#64) ↦₆₄ᵣ* ws.drop (j.toNat + 5)) := by
  rw [wordsRO_four a j ws (by omega), drop_cons ws (i := j.toNat + 4) (by omega), pointsToWords64RO_cons, add40]

/-- A list with a word is its first word and the rest. -/
theorem drop_cons_all (ws : List (BitVec 64)) (h : 0 < ws.length) : ws = ws.getD 0 0#64 :: ws.drop 1 := drop_cons ws (i := 0) h

/-- A read-only word array around the two cells at `j`. -/
theorem wordsRO_two (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat + 2 ≤ ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ᵣ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄ᵣ ws.getD (j.toNat + 1) 0#64) ∗
        ((a + j * 8#64 + 16#64) ↦₆₄ᵣ* ws.drop (j.toNat + 2)) := by
  rw [ConLecheX86.WordArrays.wordsRO_splitB a j ws (by omega), drop_cons ws (i := j.toNat + 1) (by omega), pointsToWords64RO_cons, add16]

/-- **The high word of a product by `2 ^ (64 - k)`.** -/
theorem mul_hi (v : BitVec 64) {k : Nat} (h0 : 0 < k) (hk : k < 64) : BitVec.ofInt 64 ((v.unsigned * (BitVec.ofNat 64 (2 ^ (64 - k))).unsigned) >>> 64) = v >>> k := by
  have hp : 2 ^ (64 - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hP : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have e : (v.unsigned * (BitVec.ofNat 64 (2 ^ (64 - k))).unsigned) >>> 64 = ((v.toNat * 2 ^ (64 - k) / 2 ^ 64 : Nat) : Int) := by
    show ((v.toNat : Int) * ((BitVec.ofNat 64 (2 ^ (64 - k))).toNat : Int)) >>> 64 = _
    rw [ofNat_lt hp, ← Int.natCast_mul]
    show (((v.toNat * 2 ^ (64 - k)) >>> 64 : Nat) : Int) = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [e, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, ← hP, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hP ▸ v.isLt))

/-- **The low word.** -/
theorem mul_lo (v : BitVec 64) {k : Nat} (h0 : 0 < k) : v * BitVec.ofNat 64 (2 ^ (64 - k)) = v <<< (64 - k) := by
  have hp : 2 ^ (64 - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_lt hp]

/-- `negl %ecx`, `shlq %cl`: the factor from the count. -/
theorem factor (v : BitVec 64) (h : 0 < v.toNat % 64) :
    1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (-(BitVec.setWidth 32 v &&& 63#32)))).toNat &&& 63) = BitVec.ofNat 64 (2 ^ (64 - v.toNat % 64)) := by
  have hc : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (-(BitVec.setWidth 32 v &&& 63#32)))).toNat &&& 63 = 64 - v.toNat % 64 := by
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_neg, k32_toNat, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_zero]
    omega
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Word `i` of the result from its two parts. -/
theorem word_or (L : List (BitVec 64)) (k i : Nat) : L.getD (i + 1) 0#64 <<< (64 - k) ||| L.getD i 0#64 >>> k = shrWord L k i := BitVec.or_comm _ _

/-! ## The cut table -/

inductive Cut | entry | kz | four | loop | k0f | k0 | strip

section Regions

variable [XHost]

/-- The return cell, the input apart at `w`, the out buffer's words `W`. -/
def Mem (x : ShrArgs) (R : SepProp) (ra : Int64) (W : List (BitVec 64)) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 0 ∗
    (((x.pa ↦₆₄ᵣ* x.a.take (wq x)) ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* Aq x) ∗ (s.regs.r10.toBitVec ↦₆₄* W)) ∗ R)

/-- The factor of the words. -/
def Mq (x : ShrArgs) : BitVec 64 := BitVec.ofNat 64 (2 ^ (64 - kq x))

/-- What holds at the loops' heads. -/
def Head (x : ShrArgs) (t s : MachineData) : Prop := Common x t s ∧ Acc x s ∧ s.regs.rdi.toBitVec = x.pa + BitVec.ofNat 64 (8 * wq x)

/-- And at those of the shift: the factor, the part of word `i` that waits. -/
def Shift (x : ShrArgs) (s : MachineData) : Prop :=
  s.regs.rsi.toBitVec.toNat = mq x - 1 ∧ s.regs.r11.toBitVec = Mq x ∧ 0 < kq x ∧ s.regs.r8.toBitVec = (Aq x).getD s.regs.r9.toBitVec.toNat 0#64 >>> kq x

def cuts (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_shr"
    | .kz => "nat_shr__k0"
    | .four => "nat_shr__four"
    | .loop => "nat_shr__loop"
    | .k0f => "nat_shr__k0_four"
    | .k0 => "nat_shr__k0_loop"
    | .strip => "nat_shr__strip_loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natShrC.args x s ∧ natShrC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .kz => fun s => Head x t s ∧ s.regs.rsi.toBitVec.toNat = mq x ∧ kq x = 0
    | .four => fun s => Head x t s ∧ Shift x s ∧ s.regs.rcx.toBitVec.toNat = mq x - 4 ∧ s.regs.r9.toBitVec.toNat + 5 ≤ mq x
    | .loop => fun s => Head x t s ∧ Shift x s ∧ s.regs.r9.toBitVec.toNat ≤ mq x - 1
    | .k0f => fun s => Head x t s ∧ s.regs.rsi.toBitVec.toNat = mq x ∧ kq x = 0 ∧ s.regs.rcx.toBitVec.toNat = mq x - 3 ∧ s.regs.r9.toBitVec.toNat + 4 ≤ mq x
    | .k0 => fun s => Head x t s ∧ s.regs.rsi.toBitVec.toNat = mq x ∧ kq x = 0 ∧ s.regs.r9.toBitVec.toNat ≤ mq x
    | .strip => fun s => Common x t s ∧ Acc x s ∧ s.regs.rax.toBitVec.toNat ≤ mq x ∧
        natOfWords ((outW x).take s.regs.rax.toBitVec.toNat) = Nat.shiftRight (natOfWords x.a) x.s.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natShrC.pre x t.noMem ∗ R))
    | .kz => fun s => SepProp.Satisfies (Mem x R ra x.o s)
    | .four | .loop | .k0f | .k0 => fun s =>
        SepProp.Satisfies (Mem x R ra (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++ x.o.drop s.regs.r9.toBitVec.toNat) s)
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (s.regs.r10.toBitVec ↦₆₄* outW x)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .kz => fun _ => 2 ^ 63
    | .four | .k0f => fun s => 2 ^ 60 + 2 * (mq x - s.regs.r9.toBitVec.toNat) + 1
    | .loop | .k0 => fun s => 2 ^ 60 + 2 * (mq x - s.regs.r9.toBitVec.toNat)
    | .strip => fun s => s.regs.rax.toBitVec.toNat

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- `nat_shr__strip_loop`: a zero word at the top is taken off. -/
theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, hacc, hl, hv⟩ := hpre
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  have hmle := mq_le x
  have hOl := outW_length x hao
  xrun hk
  ·
    rename_i _ hnz
    have hpos : 0 < s.regs.rax.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rax.toBitVec.toNat with h | h
      · exfalso
        have : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      · exact h
    have hp1 := pred_toNat _ hpos
    have hlt : (s.regs.rax.toBitVec - 1#64).toNat < (outW x).length := by omega
    rw [ConLecheX86.WordArrays.words_splitB _ (s.regs.rax.toBitVec - 1#64) (outW x) hlt, Cells.addr_top]
    xrun hk
    ·
      rename_i h0
      rw [hp1] at h0
      xcut .strip
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, ?_, ?_⟩
        · show (s.regs.rax.toBitVec - 1#64).toNat ≤ mq x
          omega
        · show natOfWords ((outW x).take (s.regs.rax.toBitVec - 1#64).toNat) = _
          rw [hp1, strip_step _ hpos h0]; exact hv
      · show m ⊨ _
        rw [ConLecheX86.WordArrays.words_splitB _ (s.regs.rax.toBitVec - 1#64) (outW x) hlt, Cells.addr_top,
          BitVec.sub_add_cancel]
        xsep hm
      · show (s.regs.rax.toBitVec - 1#64).toNat < s.regs.rax.toBitVec.toNat
        omega
    ·
      rename_i hne
      rw [hp1] at hne
      xend
      have hres : ShrResult x s.regs.rax.toBitVec (outW x) :=
        result_main x hao _ hl hv (strip_canonical _ (by omega) (Or.inr (by
          intro h; rw [h] at hne; exact absurd hne (by decide))))
      refine sh_ret (outW x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hres ?_
      show m ⊨ _
      rw [hr10, hsp] at hm
      rw [ConLecheX86.WordArrays.words_splitB x.po (s.regs.rax.toBitVec - 1#64) (outW x) hlt, Cells.addr_top,
        BitVec.sub_add_cancel]
      xsep hm
  ·
    rename_i _ hz
    xend
    rw [hr10, hsp] at hm
    have hres : ShrResult x s.regs.rax.toBitVec (outW x) :=
      result_main x hao _ hl hv (strip_canonical _ (by omega) (Or.inl (by rw [hz]; rfl)))
    exact sh_ret (outW x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hres hm

set_option maxHeartbeats 4000000 in
/-- `nat_shr__four`. -/
theorem r_four {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .four := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi⟩, ⟨hsi, hr11, hk0, hr8⟩, hcx, hi⟩ := hpre
  have hA := Aq_length x
  have hmle := mq_le x
  have hlen : (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++ x.o.drop s.regs.r9.toBitVec.toNat).length = x.o.length := by
    simp only [List.length_append, shrWords_length, List.length_drop]; omega
  have hkl := kq_lt x
  have hl := shrWords_length (Aq x) (kq x) s.regs.r9.toBitVec.toNat
  have front : (shrWords (Aq x) (kq x) (s.regs.r9.toBitVec.toNat + 4) ++ x.o.drop (s.regs.r9.toBitVec.toNat + 4)).length = x.o.length := by
    simp only [List.length_append, shrWords_length, List.length_drop]; omega
  have hi4 : (s.regs.r9.toBitVec + 4#64).toNat = s.regs.r9.toBitVec.toNat + 4 := inc4 (by omega)
  have hhi := fun v : BitVec 64 => mul_hi v hk0 hkl
  have hlo := fun v : BitVec 64 => mul_lo v hk0
  have hO : Head x t s := ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi⟩
  simp only [Mem]
  rw [wordsRO_five _ s.regs.r9.toBitVec (Aq x) (by omega), words_four _ s.regs.r9.toBitVec _ (by omega), Cells.out_take _ _ hl, old_drop4 hl]
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hi4, hcx] at hlt
    xcut .four
    · refine ⟨hO, ⟨hsi, hr11, hk0, ?_⟩, hcx, by rw [hi4]; omega⟩
      show BitVec.ofInt 64 _ = _
      rw [hr11, Mq, hhi, hi4]
    · simp only [Mem]
      simp only [hr11, Mq, hhi, hlo, hr8, word_or] at hm
      rw [hi4, wordsRO_five _ s.regs.r9.toBitVec (Aq x) (by omega), words_four _ s.regs.r9.toBitVec _ (by rw [front]; omega), shrWords_four, four_take hl, (four_get hl).1, (four_get hl).2.1,
        (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega
  ·
    xcut .loop
    · refine ⟨hO, ⟨hsi, hr11, hk0, ?_⟩, by rw [hi4]; omega⟩
      show BitVec.ofInt 64 _ = _
      rw [hr11, Mq, hhi, hi4]
    · simp only [Mem]
      simp only [hr11, Mq, hhi, hlo, hr8, word_or] at hm
      rw [hi4, wordsRO_five _ s.regs.r9.toBitVec (Aq x) (by omega), words_four _ s.regs.r9.toBitVec _ (by rw [front]; omega), shrWords_four, four_take hl, (four_get hl).1, (four_get hl).2.1,
        (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega

set_option maxHeartbeats 4000000 in
/-- `nat_shr__loop`: a word from the part that waits and the next word; or the top word. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi⟩, ⟨hsi, hr11, hk0, hr8⟩, hi⟩ := hpre
  have hA := Aq_length x
  have hmle := mq_le x
  have hkl := kq_lt x
  have hm0 : 0 < mq x := by unfold mq; omega
  have hl := shrWords_length (Aq x) (kq x) s.regs.r9.toBitVec.toNat
  have hhi := fun v : BitVec 64 => mul_hi v hk0 hkl
  have hlo := fun v : BitVec 64 => mul_lo v hk0
  have hO : Head x t s := ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi⟩
  have hlenO : s.regs.r9.toBitVec.toNat < (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++ x.o.drop s.regs.r9.toBitVec.toNat).length := by
    simp only [List.length_append, shrWords_length, List.length_drop]; omega
  have hlenN : s.regs.r9.toBitVec.toNat < (shrWords (Aq x) (kq x) (s.regs.r9.toBitVec.toNat + 1) ++ x.o.drop (s.regs.r9.toBitVec.toNat + 1)).length := by
    simp only [List.length_append, shrWords_length, List.length_drop]; omega
  have hi1 : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r9.toBitVec.toNat + 1 := inc1 (by omega)
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hsi] at hlt
    simp only [Mem]
    rw [wordsRO_two _ s.regs.r9.toBitVec (Aq x) (by omega), ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlenO, Cells.out_take _ _ hl, Cells.out_drop _ _ hl]
    xrun hk
    xcut .loop
    · refine ⟨hO, ⟨hsi, hr11, hk0, ?_⟩, by rw [hi1]; omega⟩
      show BitVec.ofInt 64 _ = _
      rw [hr11, Mq, hhi, hi1]
    · simp only [Mem]
      simp only [hr11, Mq, hlo, hr8, word_or] at hm
      rw [hi1, wordsRO_two _ s.regs.r9.toBitVec (Aq x) (by omega), ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlenN, shrWords_succ,
        Cells.new_take _ _ _ hl, Cells.new_getD _ _ _ hl, Cells.new_drop _ _ _ hl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    have hge := ult_ge hge
    rw [hsi] at hge
    have hi' : s.regs.r9.toBitVec.toNat = mq x - 1 := by omega
    have e9 : s.regs.r9.toBitVec = s.regs.rsi.toBitVec := BitVec.eq_of_toNat_eq (by rw [hi', hsi])
    have hs1 : (s.regs.rsi.toBitVec + 1#64).toNat = mq x := by rw [inc1 (by omega), hsi]; omega
    simp only [Mem]
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlenO, Cells.out_take _ _ hl, Cells.out_drop _ _ hl, e9]
    xrun hk
    xcut .strip
    · refine ⟨hO.1, hO.2.1, ?_, ?_⟩
      · show (s.regs.rsi.toBitVec + 1#64).toNat ≤ mq x; omega
      · show natOfWords ((outW x).take (s.regs.rsi.toBitVec + 1#64).toNat) = _
        rw [hs1]; exact outW_value x (by omega)
    · rw [e9] at hl hlenN
      rw [hr8, e9, hdi] at hm
      rw [a_split x (by omega), outW_top x hm0, ← hsi, ← shrWords_succ, ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlenN, shrWords_succ,
        Cells.new_take _ _ _ hl, Cells.new_getD _ _ _ hl, Cells.new_drop _ _ _ hl, shrWord_top _ _ _ (by omega)]
      xsep hm
    · show (s.regs.rsi.toBitVec + 1#64).toNat < _; omega

set_option maxHeartbeats 4000000 in
/-- `nat_shr__k0`: a shift by whole words: how many? -/
theorem r_kz {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .kz := by
  xenter hk
  obtain ⟨hO, hsi, hkz⟩ := hpre
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi⟩ := id hO
  have hmle := mq_le x
  have h0 : shrWords (Aq x) (kq x) 0 ++ x.o.drop 0 = x.o := rfl
  xrun hk
  · xcut .k0
    · exact ⟨hO, hsi, hkz, Nat.zero_le _⟩
    · rw [h0]; exact hm
    · show 2 ^ 60 + 2 * (mq x - 0) < 2 ^ 63; omega
  · rename_i h3
    have h3 := ult_lt h3
    rw [show (3#64).toNat = 3 from rfl, hsi] at h3
    xcut .k0f
    · refine ⟨hO, hsi, hkz, by rw [sub3 (by omega), hsi], ?_⟩
      show 0 + 4 ≤ _; omega
    · rw [h0]; exact hm
    · show 2 ^ 60 + 2 * (mq x - 0) + 1 < 2 ^ 63; omega

set_option maxHeartbeats 4000000 in
theorem r_k0f {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .k0f := by
  xenter hk
  obtain ⟨hO, hsi, hkz, hcx, hi⟩ := hpre
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi⟩ := id hO
  have hA := Aq_length x
  have hmle := mq_le x
  have hl := shrWords_length (Aq x) (kq x) s.regs.r9.toBitVec.toNat
  have hlen : (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++ x.o.drop s.regs.r9.toBitVec.toNat).length = x.o.length := by
    simp only [List.length_append, shrWords_length, List.length_drop]; omega
  have front : (shrWords (Aq x) (kq x) (s.regs.r9.toBitVec.toNat + 4) ++ x.o.drop (s.regs.r9.toBitVec.toNat + 4)).length = x.o.length := by
    simp only [List.length_append, shrWords_length, List.length_drop]; omega
  have hi4 : (s.regs.r9.toBitVec + 4#64).toNat = s.regs.r9.toBitVec.toNat + 4 := inc4 (by omega)
  have hw : ∀ i, shrWord (Aq x) (kq x) i = (Aq x).getD i 0#64 := fun i => by rw [hkz]; exact shrWord_zero _ _
  simp only [Mem]
  rw [wordsRO_four _ s.regs.r9.toBitVec (Aq x) (by omega), words_four _ s.regs.r9.toBitVec _ (by omega), Cells.out_take _ _ hl, old_drop4 hl]
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hi4, hcx] at hlt
    xcut .k0f
    · exact ⟨hO, hsi, hkz, hcx, by rw [hi4]; omega⟩
    · simp only [Mem]
      rw [hi4, wordsRO_four _ s.regs.r9.toBitVec (Aq x) (by omega), words_four _ s.regs.r9.toBitVec _ (by rw [front]; omega), shrWords_four, four_take hl, (four_get hl).1,
        (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl, hw, hw, hw, hw]
      xsep hm
    · rw [hi4]; omega
  ·
    xcut .k0
    · exact ⟨hO, hsi, hkz, by rw [hi4]; omega⟩
    · simp only [Mem]
      rw [hi4, wordsRO_four _ s.regs.r9.toBitVec (Aq x) (by omega), words_four _ s.regs.r9.toBitVec _ (by rw [front]; omega), shrWords_four, four_take hl, (four_get hl).1,
        (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl, hw, hw, hw, hw]
      xsep hm
    · rw [hi4]; omega

set_option maxHeartbeats 4000000 in
theorem r_k0 {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .k0 := by
  xenter hk
  obtain ⟨hO, hsi, hkz, hi⟩ := hpre
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi⟩ := id hO
  have hA := Aq_length x
  have hmle := mq_le x
  have hl := shrWords_length (Aq x) (kq x) s.regs.r9.toBitVec.toNat
  have hi1 : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r9.toBitVec.toNat + 1 := inc1 (by omega)
  have hw : ∀ i, shrWord (Aq x) (kq x) i = (Aq x).getD i 0#64 := fun i => by rw [hkz]; exact shrWord_zero _ _
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hsi] at hlt
    have hlenO : s.regs.r9.toBitVec.toNat < (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++ x.o.drop s.regs.r9.toBitVec.toNat).length := by
      simp only [List.length_append, shrWords_length, List.length_drop]; omega
    have hlenN : s.regs.r9.toBitVec.toNat < (shrWords (Aq x) (kq x) (s.regs.r9.toBitVec.toNat + 1) ++ x.o.drop (s.regs.r9.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, shrWords_length, List.length_drop]; omega
    simp only [Mem]
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r9.toBitVec (Aq x) (by omega), ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlenO, Cells.out_take _ _ hl,
      Cells.out_drop _ _ hl]
    xrun hk
    xcut .k0
    · exact ⟨hO, hsi, hkz, by rw [hi1]; omega⟩
    · simp only [Mem]
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r9.toBitVec (Aq x) (by omega), ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlenN, shrWords_succ,
        Cells.new_take _ _ _ hl, Cells.new_getD _ _ _ hl, Cells.new_drop _ _ _ hl, hw]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    have hge := ult_ge hge
    rw [hsi] at hge
    have hi' : s.regs.r9.toBitVec.toNat = mq x := by omega
    xcut .strip
    · refine ⟨hO.1, hO.2.1, ?_, ?_⟩
      · show s.regs.rsi.toBitVec.toNat ≤ mq x; omega
      · show natOfWords ((outW x).take s.regs.rsi.toBitVec.toNat) = _
        rw [hsi]; exact outW_value x (by omega)
    · simp only [Mem] at hm
      rw [hi', hdi] at hm
      rw [a_split x (by omega), outW]
      xsep hm
    · show s.regs.rsi.toBitVec.toNat < _; omega

set_option maxHeartbeats 4000000 in
/-- The entry: room, whole words, bits; the factor and the first word's upper part. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, ha53, ho53⟩, ⟨hra, hwo⟩, hrS⟩ := hpre
  have hp : natShrC.pre x t.noMem = ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o)) := by rw [natShrC_eq]
  rw [hp]
  have hla : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact ofNat_lt (by omega)
  have hlo : s.regs.r8.toBitVec.toNat = x.o.length := by rw [hr8]; exact ofNat_lt (by omega)
  have hw : (s.regs.rdx.toBitVec >>> 6).toNat = wq x := by rw [w_toNat, hdx]; rfl
  xrun hk
  ·
    rename_i hfit _ _ hwl _ hkz
    have hfit := ult_ge hfit
    have hwl := ult_lt hwl
    rw [hla, hlo] at hfit
    rw [hla, hw] at hwl
    have hk0 : kq x = 0 := by have := k_zero _ hkz; rw [hdx] at this; exact this
    have hwl' : x.s.toNat / 64 < x.a.length := hwl
    xcut .kz
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, by omega, ho53, hwl, hcx⟩, ⟨?_, by rw [hcx]; exact hwo, hrS⟩, ?_⟩, ?_, hk0⟩
      · rw [hdi, hdx, ap_eqx]; exact acc_ap x hra (by omega)
      · rw [hdi, hdx, ap_eq]; rfl
      · rw [hsi, hdx, m_eq _ ha53 hwl']; exact ofNat_lt (by omega)
    · simp only [Mem]
      rw [a_split x (by omega)] at hm
      rw [hdi, hdx, ap_eqx, hcx]
      xsep hm
  ·
    rename_i hfit _ _ hwl _ hkz _ _
    have hfit := ult_ge hfit
    have hwl := ult_lt hwl
    rw [hla, hlo] at hfit
    rw [hla, hw] at hwl
    have hk0 : 0 < kq x := by have := k_ne_zero _ hkz; rw [hdx] at this; exact this
    have hwl' : x.s.toNat / 64 < x.a.length := hwl
    have hkl := kq_lt x
    have hmle := mq_le x
    have hA := Aq_length x
    have hm0 : 0 < mq x := by unfold mq; omega
    have hf := factor s.regs.rdx.toBitVec (by rw [hdx]; exact hk0)
    rw [hdx] at hf
    have hrA : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec >>> 6 * 8#64) (8 * (Aq x).length) := by rw [hdi, hdx, ap_eqx]; exact acc_ap x hra (by omega)
    have hms : (s.regs.rsi.toBitVec - s.regs.rdx.toBitVec >>> 6 - 1#64).toNat = mq x - 1 := by rw [hsi, hdx, m1_eq _ ha53 hwl']; exact ofNat_lt (by omega)
    have h0 : shrWords (Aq x) (kq x) 0 ++ x.o.drop 0 = x.o := rfl
    have hap : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec >>> 6 * 8#64 = x.pa + BitVec.ofNat 64 (8 * wq x) := by rw [hdi, hdx, ap_eqx]
    rw [a_split x (by omega), ← hap, drop_cons_all (Aq x) (by omega), pointsToWords64RO_cons]
    have h11 : ∀ q : MachineData, q.regs.r11.toBitVec = 1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (-(BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 63#32)))).toNat &&& 63) →
        q.regs.r11.toBitVec = Mq x := fun q h => by rw [h, hdx, hf]; rfl
    have h8 : BitVec.ofInt 64 ((((Aq x).getD 0 0#64).unsigned *
        (1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (-(BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 63#32)))).toNat &&& 63)).unsigned) >>> 64) = (Aq x).getD 0 0#64 >>> kq x := by
      rw [hdx, hf]; exact mul_hi _ hk0 hkl
    xrun hk
    ·
      xcut .loop
      · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, by omega, ho53, hwl, hcx⟩, ⟨hrA, by rw [hcx]; exact hwo, hrS⟩, hap⟩, ⟨hms, h11 _ rfl, hk0, h8⟩, Nat.zero_le _⟩
      · simp only [Mem]
        rw [h0, drop_cons_all (Aq x) (by omega), pointsToWords64RO_cons, hcx]
        xsep hm
      · show 2 ^ 60 + 2 * (mq x - 0) < 2 ^ 64; omega
    ·
      rename_i h3
      have h3 := ult_lt h3
      rw [show (3#64).toNat = 3 from rfl, hms] at h3
      xcut .four
      · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, by omega, ho53, hwl, hcx⟩, ⟨hrA, by rw [hcx]; exact hwo, hrS⟩, hap⟩, ⟨hms, h11 _ rfl, hk0, h8⟩, ?_, ?_⟩
        · have hv : (s.regs.rsi.toBitVec - s.regs.rdx.toBitVec >>> 6).toNat = mq x := by rw [hsi, hdx, m_eq _ ha53 hwl']; exact ofNat_lt (by omega)
          show (s.regs.rsi.toBitVec - s.regs.rdx.toBitVec >>> 6 - 4#64).toNat = mq x - 4
          rw [BitVec.toNat_sub, hv, BitVec.toNat_ofNat]; omega
        · show 0 + 5 ≤ _; omega
      · simp only [Mem]
        rw [h0, drop_cons_all (Aq x) (by omega), pointsToWords64RO_cons, hcx]
        xsep hm
      · show 2 ^ 60 + 2 * (mq x - 0) + 1 < 2 ^ 64; omega
  ·
    rename_i hfit
    have hfit := ult_lt hfit
    rw [hla, hlo] at hfit
    xend
    rw [hsp] at hm
    refine sh_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact nofit_eq ▸ result_nofit x hfit
  ·
    rename_i hfit _ _ hwl _
    have hfit := ult_ge hfit
    have hwl := ult_ge hwl
    rw [hla, hlo] at hfit
    rw [hla, hw] at hwl
    xend
    rw [hsp] at hm
    refine sh_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact result_zero x (by omega) (by omega)

/-- **`nat_shr` meets its contract**, its code placed anywhere. -/
theorem nat_shr_meets_code {k : Nat} (hk : XInfixAt code k) : natShrC.Meets 0 (Kraken.Labels.label! "nat_shr") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .kz => r_kz hk x R ra t
      | .four => r_four hk x R ra t
      | .loop => r_loop hk x R ra t
      | .k0f => r_k0f hk x R ra t
      | .k0 => r_k0 hk x R ra t
      | .strip => r_strip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end Regions

end ConLecheX86.F2.Prove.Nat.ShrRun
