import ConLecheX86.Pilot.NatAdd
import ConLecheX86.F2.Pilot.FourWords
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Pilot ConLecheX86.F2.Pilot

namespace ConLecheX86.F2.Pilot.NatAddRun

/-- `pilot_nat_add:` (8 instructions). -/
def b0 : Program := ⸨prog|
pilot_nat_add:
  cmpq %rcx,%rsi
  jae pilot_nat_add__ordered
  movq %rdi,%rax
  movq %rdx,%rdi
  movq %rax,%rdx
  movq %rsi,%rax
  movq %rcx,%rsi
  movq %rax,%rcx⸩

/-- `pilot_nat_add__ordered:` (13 instructions). -/
def b1 : Program := ⸨prog|
pilot_nat_add__ordered:
  cmpq %rsi,%r9
  jbe pilot_nat_add__nofit
  movq %rsi,%r11
  subq %rcx,%r11
  movq %r11,%rsi
  andq $3,%r11
  shrq $2,%rsi
  movq %rcx,%r9
  andq $3,%rcx
  xorl %r10d,%r10d
  shrq $2,%r9
  testq %r9,%r9
  je pilot_nat_add__rest⸩

/-- `pilot_nat_add__four:` (15 instructions). -/
def b2 : Program := ⸨prog|
pilot_nat_add__four:
  movq (%rdi,%r10,8),%rax
  adcq (%rdx,%r10,8),%rax
  movq %rax,(%r8,%r10,8)
  movq 8(%rdi,%r10,8),%rax
  adcq 8(%rdx,%r10,8),%rax
  movq %rax,8(%r8,%r10,8)
  movq 16(%rdi,%r10,8),%rax
  adcq 16(%rdx,%r10,8),%rax
  movq %rax,16(%r8,%r10,8)
  movq 24(%rdi,%r10,8),%rax
  adcq 24(%rdx,%r10,8),%rax
  movq %rax,24(%r8,%r10,8)
  leaq 4(%r10),%r10
  decq %r9
  jne pilot_nat_add__four⸩

/-- `pilot_nat_add__rest:` (1 instructions). -/
def b3 : Program := ⸨prog|
pilot_nat_add__rest:
  incq %rcx⸩

/-- `pilot_nat_add__rest_l:` (7 instructions). -/
def b4 : Program := ⸨prog|
pilot_nat_add__rest_l:
  decq %rcx
  je pilot_nat_add__alone
  movq (%rdi,%r10,8),%rax
  adcq (%rdx,%r10,8),%rax
  movq %rax,(%r8,%r10,8)
  incq %r10
  jmp pilot_nat_add__rest_l⸩

/-- `pilot_nat_add__alone:` (2 instructions). -/
def b5 : Program := ⸨prog|
pilot_nat_add__alone:
  incq %rsi
  jmp pilot_nat_add__alone4_t⸩

/-- `pilot_nat_add__alone4:` (13 instructions). -/
def b6 : Program := ⸨prog|
pilot_nat_add__alone4:
  movq (%rdi,%r10,8),%rax
  adcq $0,%rax
  movq %rax,(%r8,%r10,8)
  movq 8(%rdi,%r10,8),%rax
  adcq $0,%rax
  movq %rax,8(%r8,%r10,8)
  movq 16(%rdi,%r10,8),%rax
  adcq $0,%rax
  movq %rax,16(%r8,%r10,8)
  movq 24(%rdi,%r10,8),%rax
  adcq $0,%rax
  movq %rax,24(%r8,%r10,8)
  leaq 4(%r10),%r10⸩

/-- `pilot_nat_add__alone4_t:` (3 instructions). -/
def b7 : Program := ⸨prog|
pilot_nat_add__alone4_t:
  decq %rsi
  jne pilot_nat_add__alone4
  incq %r11⸩

/-- `pilot_nat_add__alone_l:` (7 instructions). -/
def b8 : Program := ⸨prog|
pilot_nat_add__alone_l:
  decq %r11
  je pilot_nat_add__tail
  movq (%rdi,%r10,8),%rax
  adcq $0,%rax
  movq %rax,(%r8,%r10,8)
  incq %r10
  jmp pilot_nat_add__alone_l⸩

/-- `pilot_nat_add__tail:` (4 instructions). -/
def b9 : Program := ⸨prog|
pilot_nat_add__tail:
  movq %r10,%rax
  jae pilot_nat_add__done
  movq $1,(%r8,%r10,8)
  incq %rax⸩

/-- `pilot_nat_add__done:` (1 instructions). -/
def b10 : Program := ⸨prog|
pilot_nat_add__done:
  retq⸩

/-- `pilot_nat_add__nofit:` (2 instructions). -/
def b11 : Program := ⸨prog|
pilot_nat_add__nofit:
  movq $-1,%rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

/-! ## The words of the loop -/

/-- Word `i` of the sum. -/
def addW (A B : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((A.getD i 0#64).toNat + (B.getD i 0#64).toNat + (addLoop A B i).2.toNat)

theorem addLoop_one (A B : List (BitVec 64)) (i : Nat) : (addLoop A B (i + 1)).1 = (addLoop A B i).1 ++ [addW A B i] := rfl

theorem addLoop_four (A B : List (BitVec 64)) (i : Nat) :
    (addLoop A B (i + 4)).1 = (addLoop A B i).1 ++ [addW A B i, addW A B (i + 1), addW A B (i + 2), addW A B (i + 3)] := by
  rw [addLoop_one, addLoop_one, addLoop_one, addLoop_one]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- `adcq B[i]` on `A[i]` with the carry of `i` words: the word. -/
theorem step_val (A B : List (BitVec 64)) (i : Nat) :
    B.getD i 0#64 + A.getD i 0#64 + BitVec.ofNat 64 (addLoop A B i).2.toNat = addW A B i := adc_val _ _ _

/-- The same: the carry out. -/
theorem step_cf (A B : List (BitVec 64)) (i : Nat) :
    (X86WP.Flags.adc (w := .W64) (B.getD i 0#64) (A.getD i 0#64) (addLoop A B i).2).cf = (addLoop A B (i + 1)).2 := by
  rw [adc_cf]; rfl

/-! ## The cut table -/

inductive Cut | entry | four (sw : Bool) | rest (sw : Bool) | alone4 (sw : Bool) | alone (sw : Bool)

variable [XHost]

/-- What holds at the four loops' heads: the buffers, and the carry of `r10` words in CF. -/
def Regs (x : Args) (t : MachineData) (sw : Bool) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pA sw ∧ s.regs.rdx.toBitVec = x.pB sw ∧ s.regs.r8.toBitVec = x.po ∧
  (x.B sw).length ≤ (x.A sw).length ∧ (x.A sw).length < x.o.length ∧ x.o.length < 2 ^ 53 ∧
  s.status.cf = (addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).2 ∧ Acc x sw s

/-- The return cell, the arrays at the registers' addresses, the out buffer with the loop's words in front. -/
def Mem (x : Args) (R : SepProp) (ra : Int64) (sw : Bool) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 0 ∗
    (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.A sw) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.B sw) ∗
      (s.regs.r8.toBitVec ↦₆₄* ((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat))) ∗ R)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pilot_nat_add"
    | .four _ => "pilot_nat_add__four"
    | .rest _ => "pilot_nat_add__rest_l"
    | .alone4 _ => "pilot_nat_add__alone4_t"
    | .alone _ => "pilot_nat_add__alone_l"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natAddC.args x s ∧ natAddC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .four sw => fun s => Regs x t sw s ∧ 1 ≤ s.regs.r9.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + 4 * s.regs.r9.toBitVec.toNat + s.regs.rcx.toBitVec.toNat = (x.B sw).length ∧
        (x.B sw).length + 4 * s.regs.rsi.toBitVec.toNat + s.regs.r11.toBitVec.toNat = (x.A sw).length
    | .rest sw => fun s => Regs x t sw s ∧ 1 ≤ s.regs.rcx.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + s.regs.rcx.toBitVec.toNat = (x.B sw).length + 1 ∧
        (x.B sw).length + 4 * s.regs.rsi.toBitVec.toNat + s.regs.r11.toBitVec.toNat = (x.A sw).length
    | .alone4 sw => fun s => Regs x t sw s ∧ 1 ≤ s.regs.rsi.toBitVec.toNat ∧ (x.B sw).length ≤ s.regs.r10.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + 4 * s.regs.rsi.toBitVec.toNat + s.regs.r11.toBitVec.toNat = (x.A sw).length + 4
    | .alone sw => fun s => Regs x t sw s ∧ 1 ≤ s.regs.r11.toBitVec.toNat ∧ (x.B sw).length ≤ s.regs.r10.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + s.regs.r11.toBitVec.toNat = (x.A sw).length + 1
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natAddC.pre x t.noMem ∗ R))
    | .four sw | .rest sw | .alone4 sw | .alone sw => fun s => SepProp.Satisfies (Mem x R ra sw s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .four sw => fun s => 8 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 7
    | .rest sw => fun s => 8 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 5
    | .alone4 sw => fun s => 8 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 3
    | .alone sw => fun s => 8 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 1

/-- A counter of at least 1 steps down by one. -/
theorem dec_toNat {v : BitVec 64} (h : 1 ≤ v.toNat) : (v - 1#64).toNat = v.toNat - 1 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem inc_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 60) : (v + 1#64).toNat = v.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem four_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 60) : (v + 4#64).toNat = v.toNat + 4 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ne_zero_toNat {v : BitVec 64} (h : (v == 0#64) = false) : v.toNat ≠ 0 := fun e => by
  have : v = 0#64 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
  rw [this] at h; exact absurd h (by decide)

theorem eq_zero_toNat {v : BitVec 64} (h : v = 0#64) : v.toNat = 0 := by rw [h]; rfl

/-- The four counts of the entry. -/
theorem counts {n m : Nat} (hn : n < 2 ^ 53) (hm : m ≤ n) :
    ((BitVec.ofNat 64 n - BitVec.ofNat 64 m) >>> 2).toNat = (n - m) / 4 ∧ (BitVec.ofNat 64 n - BitVec.ofNat 64 m &&& 3#64).toNat = (n - m) % 4 ∧
    (BitVec.ofNat 64 m >>> 2).toNat = m / 4 ∧ (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
  have e : BitVec.ofNat 64 n - BitVec.ofNat 64 m = BitVec.ofNat 64 (n - m) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h3 : ∀ v : BitVec 64, (v &&& 3#64).toNat = v.toNat % 4 := fun v => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have h2 : ∀ v : BitVec 64, (v >>> 2).toNat = v.toNat / 4 := fun v => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have a1 : (BitVec.ofNat 64 (n - m)).toNat = n - m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have a2 : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [e, h2, h3, h2, h3, a1, a2]
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `pilot_nat_add__four`: four words of both. -/
theorem r_four {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natAddC.Outcome 0 x R ra t) (.four sw) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, hcf, hrA, hrB, hwO, hrS⟩, h9, hm4, hn4⟩ := hpre
  have hl := addLoop_length (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
  have hlenO : s.regs.r10.toBitVec.toNat + 4 ≤
      ((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_drop, hl]; omega
  have hlenN : s.regs.r10.toBitVec.toNat + 4 ≤
      ((addLoop (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 4)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 4)).length := by
    simp only [List.length_append, List.length_drop, addLoop_length]; omega
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := four_toNat (by omega)
  have hiA : s.regs.r10.toBitVec.toNat + 4 ≤ (x.A sw).length := by omega
  have hiB : s.regs.r10.toBitVec.toNat + 4 ≤ (x.B sw).length := by omega
  have h9d := dec_toNat h9
  have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := inc_toNat (by omega)
  have c1 := step_cf (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
  have c2 := step_cf (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 1)
  have c3 := step_cf (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 2)
  have c4 := step_cf (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 3)
  have v1 := step_val (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
  have v2 := step_val (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 1)
  have v3 := step_val (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 2)
  have v4 := step_val (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 3)
  simp only [Mem]
  rw [wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA, wordsRO_four _ s.regs.r10.toBitVec (x.B sw) hiB,
    words_four _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, old_drop4 hl]
  xrun hk
  ·
    rename_i hne
    have h9n := ne_zero_toNat hne
    rw [h9d] at h9n
    xcut (.four sw)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, hn4⟩
      · simp only [dec_cf, hi4, hcf, c1, c2, c3, c4]
      · show 1 ≤ (s.regs.r9.toBitVec - 1#64).toNat; rw [h9d]; omega
      · show (s.regs.r10.toBitVec + 4#64).toNat + 4 * (s.regs.r9.toBitVec - 1#64).toNat + _ = _; rw [h9d, hi4]; omega
    · simp only [Mem]
      simp only [hcf, c1, c2, c3, v1, v2, v3, v4] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA, wordsRO_four _ s.regs.r10.toBitVec (x.B sw) hiB,
        words_four _ s.regs.r10.toBitVec _ hlenN, addLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega
  ·
    rename_i heq
    have h90 := eq_zero_toNat heq
    rw [h9d] at h90
    xcut (.rest sw)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, hn4⟩
      · simp only [inc_cf, dec_cf, hi4, hcf, c1, c2, c3, c4]
      · show 1 ≤ (s.regs.rcx.toBitVec + 1#64).toNat; rw [hcx1]; omega
      · show (s.regs.r10.toBitVec + 4#64).toNat + (s.regs.rcx.toBitVec + 1#64).toNat = _; rw [hcx1, hi4]; omega
    · simp only [Mem]
      simp only [hcf, c1, c2, c3, v1, v2, v3, v4] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA, wordsRO_four _ s.regs.r10.toBitVec (x.B sw) hiB,
        words_four _ s.regs.r10.toBitVec _ hlenN, addLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega

set_option maxHeartbeats 4000000 in
/-- `pilot_nat_add__rest_l`: one word of both; at the end the longer number's own words. -/
theorem r_rest {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natAddC.Outcome 0 x R ra t) (.rest sw) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, hcf, hrA, hrB, hwO, hrS⟩, h1, hm4, hn4⟩ := hpre
  have hd := dec_toNat h1
  have hsi1 : (s.regs.rsi.toBitVec + 1#64).toNat = s.regs.rsi.toBitVec.toNat + 1 := inc_toNat (by omega)
  have hl := addLoop_length (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
  have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := inc_toNat (by omega)
  simp only [Mem]
  xrun hk
  rotate_left
  ·
    rename_i heq
    have h0 := eq_zero_toNat heq
    rw [hd] at h0
    xcut (.alone4 sw)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · simp only [inc_cf, dec_cf, hcf]
      · show 1 ≤ (s.regs.rsi.toBitVec + 1#64).toNat; rw [hsi1]; omega
      · show _ ≤ s.regs.r10.toBitVec.toNat; omega
      · show s.regs.r10.toBitVec.toNat + 4 * (s.regs.rsi.toBitVec + 1#64).toNat + _ = _; rw [hsi1]; omega
    · simp only [Mem]; xsep hm
    · omega
  ·
    rename_i hne
    have h0 := ne_zero_toNat hne
    rw [hd] at h0
    have hiA : s.regs.r10.toBitVec.toNat < (x.A sw).length := by omega
    have hiB : s.regs.r10.toBitVec.toNat < (x.B sw).length := by omega
    have hlenO : s.regs.r10.toBitVec.toNat <
        ((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, hl]; omega
    have hlenN : s.regs.r10.toBitVec.toNat <
        ((addLoop (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 1)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, List.length_drop, addLoop_length]; omega
    have c1 := step_cf (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
    have v1 := step_val (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hiA, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.B sw) hiB,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, out_drop _ _ hl]
    xrun hk
    xcut (.rest sw)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, hn4⟩
      · simp only [inc_cf, dec_cf, hi1, hcf, c1]
      · show 1 ≤ (s.regs.rcx.toBitVec - 1#64).toNat; rw [hd]; omega
      · show (s.regs.r10.toBitVec + 1#64).toNat + (s.regs.rcx.toBitVec - 1#64).toNat = _; rw [hd, hi1]; omega
    · simp only [Mem]
      simp only [dec_cf, hcf, v1] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hiA, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.B sw) hiB,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenN, addLoop_one, new_take _ _ _ hl, new_getD _ _ _ hl, new_drop _ _ _ hl]
      xsep hm
    · rw [hi1]; omega

set_option maxHeartbeats 4000000 in
/-- `pilot_nat_add__alone4_t`: four words of the longer number, the carry added to the first of them. -/
theorem r_alone4 {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natAddC.Outcome 0 x R ra t) (.alone4 sw) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, hcf, hrA, hrB, hwO, hrS⟩, h1, hBi, hn4⟩ := hpre
  have hd := dec_toNat h1
  have hr11 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := inc_toNat (by omega)
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := four_toNat (by omega)
  simp only [Mem]
  xrun hk
  rotate_left
  ·
    rename_i hne
    have h0 := ne_zero_toNat hne
    rw [hd] at h0
    have hiA : s.regs.r10.toBitVec.toNat + 4 ≤ (x.A sw).length := by omega
    have hl := addLoop_length (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
    have hlenO : s.regs.r10.toBitVec.toNat + 4 ≤
        ((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, hl]; omega
    have hlenN : s.regs.r10.toBitVec.toNat + 4 ≤
        ((addLoop (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 4)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 4)).length := by
      simp only [List.length_append, List.length_drop, addLoop_length]; omega
    have b0 : (x.B sw).getD (s.regs.r10.toBitVec.toNat) 0#64 = 0#64 := getD_of_le _ (by omega)
    have b1 : (x.B sw).getD (s.regs.r10.toBitVec.toNat + 1) 0#64 = 0#64 := getD_of_le _ (by omega)
    have b2 : (x.B sw).getD (s.regs.r10.toBitVec.toNat + 2) 0#64 = 0#64 := getD_of_le _ (by omega)
    have b3 : (x.B sw).getD (s.regs.r10.toBitVec.toNat + 3) 0#64 = 0#64 := getD_of_le _ (by omega)
    have c1 := step_cf (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
    have c2 := step_cf (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 1)
    have c3 := step_cf (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 2)
    have c4 := step_cf (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 3)
    have v1 := step_val (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
    have v2 := step_val (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 1)
    have v3 := step_val (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 2)
    have v4 := step_val (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 3)
    rw [b0] at c1 v1; rw [b1] at c2 v2; rw [b2] at c3 v3; rw [b3] at c4 v4
    rw [BitVec.zero_add] at v1 v2 v3 v4
    rw [wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA, words_four _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, old_drop4 hl]
    xrun hk
    xcut (.alone4 sw)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · simp only [dec_cf, hi4, hcf, c1, c2, c3, c4]
      · show 1 ≤ (s.regs.rsi.toBitVec - 1#64).toNat; rw [hd]; omega
      · show _ ≤ (s.regs.r10.toBitVec + 4#64).toNat; rw [hi4]; omega
      · show (s.regs.r10.toBitVec + 4#64).toNat + 4 * (s.regs.rsi.toBitVec - 1#64).toNat + _ = _; rw [hd, hi4]; omega
    · simp only [Mem]
      simp only [dec_cf, hcf, c1, c2, c3, v1, v2, v3, v4] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA,
        words_four _ s.regs.r10.toBitVec _ hlenN, addLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega
  ·
    rename_i heq
    have h0 := eq_zero_toNat heq
    rw [hd] at h0
    xcut (.alone sw)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, hBi, ?_⟩
      · simp only [inc_cf, dec_cf, hcf]
      · show 1 ≤ (s.regs.r11.toBitVec + 1#64).toNat; rw [hr11]; omega
      · show s.regs.r10.toBitVec.toNat + (s.regs.r11.toBitVec + 1#64).toNat = _; rw [hr11]; omega
    · simp only [Mem]; xsep hm
    · omega

set_option maxHeartbeats 4000000 in
/-- `pilot_nat_add__alone_l`: one word of the longer number; at the end the carry out. -/
theorem r_alone {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natAddC.Outcome 0 x R ra t) (.alone sw) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, hcf, hrA, hrB, hwO, hrS⟩, h1, hBi, hn4⟩ := hpre
  have hd := dec_toNat h1
  have hl := addLoop_length (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
  have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := inc_toNat (by omega)
  have hlenO : s.regs.r10.toBitVec.toNat <
      ((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_drop, hl]; omega
  simp only [Mem]
  rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, out_drop _ _ hl]
  xrun hk
  ·
    rename_i hne
    have h0 := ne_zero_toNat hne
    rw [hd] at h0
    have hiA : s.regs.r10.toBitVec.toNat < (x.A sw).length := by omega
    have hlenN : s.regs.r10.toBitVec.toNat <
        ((addLoop (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 1)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, List.length_drop, addLoop_length]; omega
    have b0 : (x.B sw).getD (s.regs.r10.toBitVec.toNat) 0#64 = 0#64 := getD_of_le _ (by omega)
    have c1 := step_cf (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
    have v1 := step_val (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat
    rw [b0] at c1 v1
    rw [BitVec.zero_add] at v1
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hiA]
    xrun hk
    xcut (.alone sw)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · simp only [inc_cf, dec_cf, hi1, hcf, c1]
      · show 1 ≤ (s.regs.r11.toBitVec - 1#64).toNat; rw [hd]; omega
      · show _ ≤ (s.regs.r10.toBitVec + 1#64).toNat; rw [hi1]; omega
      · show (s.regs.r10.toBitVec + 1#64).toNat + (s.regs.r11.toBitVec - 1#64).toNat = _; rw [hd, hi1]; omega
    · simp only [Mem]
      simp only [dec_cf, hcf, v1] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hiA,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenN, addLoop_one, new_take _ _ _ hl, new_getD _ _ _ hl, new_drop _ _ _ hl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i heq hc
    have h0 := eq_zero_toNat heq
    rw [hd] at h0
    have hin : s.regs.r10.toBitVec.toNat = (x.A sw).length := by omega
    have hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (x.A sw).length := BitVec.eq_of_toNat_eq (by rw [hin, BitVec.toNat_ofNat]; omega)
    rw [nc_dec, hcf, hin, addLoop_sw, Bool.not_eq_true'] at hc
    xend
    refine na_ret ((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · show AddResult x s.regs.r10.toBitVec _
      rw [hin, addLoop_sw, hr10]
      exact result_nocarry x _ (max_sw x sw hBA) (by omega) (by omega) hc
    · show m ⊨ _
      rw [← arrays_sw x sw, ← hdi, ← hdx, ← hr8, ← hsp, ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, out_drop _ _ hl]
      xsep hm
  ·
    rename_i heq hc
    have h0 := eq_zero_toNat heq
    rw [hd] at h0
    have hin : s.regs.r10.toBitVec.toNat = (x.A sw).length := by omega
    have hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (x.A sw).length := BitVec.eq_of_toNat_eq (by rw [hin, BitVec.toNat_ofNat]; omega)
    rw [nc_dec, hcf, hin, addLoop_sw, Bool.not_eq_false'] at hc
    have hlen' : s.regs.r10.toBitVec.toNat <
        (((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ [1#64]) ++ x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, List.length_drop, addLoop_length, List.length_singleton]; omega
    xend
    refine na_ret (((addLoop (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat).1 ++ [1#64]) ++ x.o.drop (s.regs.r10.toBitVec.toNat + 1))
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · show AddResult x (s.regs.r10.toBitVec + 1#64) _
      rw [hin, addLoop_sw, hr10, ← BitVec.ofNat_add]
      exact result_carry x _ (max_sw x sw hBA) (by omega) (by omega) hc
    · show m ⊨ _
      rw [← arrays_sw x sw, ← hdi, ← hdx, ← hr8, ← hsp, ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen', new_take _ _ _ hl, new_getD _ _ _ hl, new_drop _ _ _ hl]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The entry: the longer number first, the room, the four counts. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natAddC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53⟩, ⟨hra, hrb, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [natAddC] at hmem
  xrun hk
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have hfit : s.regs.rsi.toBitVec.ult s.regs.r9.toBitVec = true := by assumption
    have hne : (s.regs.rcx.toBitVec >>> 2 == 0#64) = false := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hge hfit
    obtain ⟨e1, e2, e3, e4⟩ := counts (n := x.a.length) (m := x.b.length) (by omega) (by omega)
    rw [← hsi, ← hcx] at e1 e2; rw [← hcx] at e3 e4
    have h0 := ne_zero_toNat hne
    rw [e3] at h0
    xcut (.four false)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, show x.b.length ≤ x.a.length by omega, show x.a.length < x.o.length by omega, ho53, rfl, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · show 1 ≤ (s.regs.rcx.toBitVec >>> 2).toNat; rw [e3]; omega
      · show 0 + 4 * (s.regs.rcx.toBitVec >>> 2).toNat + (s.regs.rcx.toBitVec &&& 3#64).toNat = x.b.length; rw [e3, e4]; omega
      · show x.b.length + 4 * ((s.regs.rsi.toBitVec - s.regs.rcx.toBitVec) >>> 2).toNat + (s.regs.rsi.toBitVec - s.regs.rcx.toBitVec &&& 3#64).toNat = x.a.length; rw [e1, e2]; omega
    · simp only [Mem]
      simp only [Args.A, Args.B, Bool.false_eq_true, ↓reduceIte]
      show m ⊨ _ ∗ _ ∗ ((_ ∗ _ ∗ (_ ↦₆₄* x.o)) ∗ R)
      rw [hdi, hdx, hr8]
      simp only [natAddC] at hm
      xsep hm
    · show 8 * (x.a.length - 0) + 7 < 2 ^ 64; omega
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have hfit : s.regs.rsi.toBitVec.ult s.regs.r9.toBitVec = false := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hge hfit
    xend
    rw [hsp] at hm
    exact na_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (result_nofit x (by omega)) hm
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have hfit : s.regs.rsi.toBitVec.ult s.regs.r9.toBitVec = true := by assumption
    have heq : s.regs.rcx.toBitVec >>> 2 = 0#64 := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hge hfit
    obtain ⟨e1, e2, e3, e4⟩ := counts (n := x.a.length) (m := x.b.length) (by omega) (by omega)
    rw [← hsi, ← hcx] at e1 e2; rw [← hcx] at e3 e4
    have h0 := eq_zero_toNat heq
    rw [e3] at h0
    xcut (.rest false)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, show x.b.length ≤ x.a.length by omega, show x.a.length < x.o.length by omega, ho53, rfl, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · show 1 ≤ ((s.regs.rcx.toBitVec &&& 3#64) + 1#64).toNat; rw [inc_toNat (by rw [e4]; omega)]; omega
      · show 0 + ((s.regs.rcx.toBitVec &&& 3#64) + 1#64).toNat = x.b.length + 1; rw [inc_toNat (by rw [e4]; omega), e4]; omega
      · show x.b.length + 4 * ((s.regs.rsi.toBitVec - s.regs.rcx.toBitVec) >>> 2).toNat + (s.regs.rsi.toBitVec - s.regs.rcx.toBitVec &&& 3#64).toNat = x.a.length; rw [e1, e2]; omega
    · simp only [Mem]
      simp only [Args.A, Args.B, Bool.false_eq_true, ↓reduceIte]
      show m ⊨ _ ∗ _ ∗ ((_ ∗ _ ∗ (_ ↦₆₄* x.o)) ∗ R)
      rw [hdi, hdx, hr8]
      simp only [natAddC] at hm
      xsep hm
    · show 8 * (x.a.length - 0) + 5 < 2 ^ 64; omega
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hfit : s.regs.rcx.toBitVec.ult s.regs.r9.toBitVec = true := by assumption
    have hne : (s.regs.rsi.toBitVec >>> 2 == 0#64) = false := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hcx, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hge hfit
    obtain ⟨e1, e2, e3, e4⟩ := counts (n := x.b.length) (m := x.a.length) (by omega) (by omega)
    rw [← hcx, ← hsi] at e1 e2; rw [← hsi] at e3 e4
    have h0 := ne_zero_toNat hne
    rw [e3] at h0
    xcut (.four true)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdx, hdi, hr8, show x.a.length ≤ x.b.length by omega, show x.b.length < x.o.length by omega, ho53, rfl, hrB, hrA, hwO, hrS⟩, ?_, ?_, ?_⟩
      · show 1 ≤ (s.regs.rsi.toBitVec >>> 2).toNat; rw [e3]; omega
      · show 0 + 4 * (s.regs.rsi.toBitVec >>> 2).toNat + (s.regs.rsi.toBitVec &&& 3#64).toNat = x.a.length; rw [e3, e4]; omega
      · show x.a.length + 4 * ((s.regs.rcx.toBitVec - s.regs.rsi.toBitVec) >>> 2).toNat + (s.regs.rcx.toBitVec - s.regs.rsi.toBitVec &&& 3#64).toNat = x.b.length; rw [e1, e2]; omega
    · simp only [Mem]
      simp only [Args.A, Args.B, Bool.false_eq_true, ↓reduceIte]
      show m ⊨ _ ∗ _ ∗ ((_ ∗ _ ∗ (_ ↦₆₄* x.o)) ∗ R)
      rw [hdi, hdx, hr8]
      simp only [natAddC] at hm
      xsep hm
    · show 8 * (x.b.length - 0) + 7 < 2 ^ 64; omega
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hfit : s.regs.rcx.toBitVec.ult s.regs.r9.toBitVec = false := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hcx, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hge hfit
    xend
    rw [hsp] at hm
    exact na_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (result_nofit x (by omega)) hm
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hfit : s.regs.rcx.toBitVec.ult s.regs.r9.toBitVec = true := by assumption
    have heq : s.regs.rsi.toBitVec >>> 2 = 0#64 := by assumption
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hcx, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hge hfit
    obtain ⟨e1, e2, e3, e4⟩ := counts (n := x.b.length) (m := x.a.length) (by omega) (by omega)
    rw [← hcx, ← hsi] at e1 e2; rw [← hsi] at e3 e4
    have h0 := eq_zero_toNat heq
    rw [e3] at h0
    xcut (.rest true)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdx, hdi, hr8, show x.a.length ≤ x.b.length by omega, show x.b.length < x.o.length by omega, ho53, rfl, hrB, hrA, hwO, hrS⟩, ?_, ?_, ?_⟩
      · show 1 ≤ ((s.regs.rsi.toBitVec &&& 3#64) + 1#64).toNat; rw [inc_toNat (by rw [e4]; omega)]; omega
      · show 0 + ((s.regs.rsi.toBitVec &&& 3#64) + 1#64).toNat = x.a.length + 1; rw [inc_toNat (by rw [e4]; omega), e4]; omega
      · show x.a.length + 4 * ((s.regs.rcx.toBitVec - s.regs.rsi.toBitVec) >>> 2).toNat + (s.regs.rcx.toBitVec - s.regs.rsi.toBitVec &&& 3#64).toNat = x.b.length; rw [e1, e2]; omega
    · simp only [Mem]
      simp only [Args.A, Args.B, Bool.false_eq_true, ↓reduceIte]
      show m ⊨ _ ∗ _ ∗ ((_ ∗ _ ∗ (_ ↦₆₄* x.o)) ∗ R)
      rw [hdi, hdx, hr8]
      simp only [natAddC] at hm
      xsep hm
    · show 8 * (x.b.length - 0) + 5 < 2 ^ 64; omega

/-- **`pilot_nat_add` meets its contract** at every placement of its code. -/
theorem pilot_nat_add_meets_code {k : Nat} (hk : XInfixAt code k) : natAddC.Meets 0 (Kraken.Labels.label! "pilot_nat_add") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .four sw => r_four hk x R ra t sw
      | .rest sw => r_rest hk x R ra t sw
      | .alone4 sw => r_alone4 hk x R ra t sw
      | .alone sw => r_alone hk x R ra t sw)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Pilot.NatAddRun
