import ConLecheX86.Prove.Nat.Sub
import ConLecheX86.F2.Pilot.FourWords
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.F2.Pilot
open ConLecheX86.Prove.Nat.Sub (Args Acc natSubC SubResult NOFIT sbb_cf ult_ofNat_ofNat out_take out_drop new_take new_getD new_drop result_nofit result_zero result_strip words_split_top ns_ret)

namespace ConLecheX86.F2.Prove.Nat.Sub

/-! ## The code -/

/-- `nat_sub:` (15 instructions). -/
def b0 : Program := ⸨prog|
nat_sub:
  cmpq %rsi,%r9
  jb nat_sub__nofit
  cmpq %rcx,%rsi
  jb nat_sub__zero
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
  je nat_sub__rest⸩

/-- `nat_sub__four:` (15 instructions). -/
def b1 : Program := ⸨prog|
nat_sub__four:
  movq (%rdi,%r10,8),%rax
  sbbq (%rdx,%r10,8),%rax
  movq %rax,(%r8,%r10,8)
  movq 8(%rdi,%r10,8),%rax
  sbbq 8(%rdx,%r10,8),%rax
  movq %rax,8(%r8,%r10,8)
  movq 16(%rdi,%r10,8),%rax
  sbbq 16(%rdx,%r10,8),%rax
  movq %rax,16(%r8,%r10,8)
  movq 24(%rdi,%r10,8),%rax
  sbbq 24(%rdx,%r10,8),%rax
  movq %rax,24(%r8,%r10,8)
  leaq 4(%r10),%r10
  decq %r9
  jne nat_sub__four⸩

/-- `nat_sub__rest:` (1 instruction). -/
def b2 : Program := ⸨prog|
nat_sub__rest:
  incq %rcx⸩

/-- `nat_sub__rest_l:` (7 instructions). -/
def b3 : Program := ⸨prog|
nat_sub__rest_l:
  decq %rcx
  je nat_sub__alone
  movq (%rdi,%r10,8),%rax
  sbbq (%rdx,%r10,8),%rax
  movq %rax,(%r8,%r10,8)
  incq %r10
  jmp nat_sub__rest_l⸩

/-- `nat_sub__alone:` (2 instructions). -/
def b4 : Program := ⸨prog|
nat_sub__alone:
  incq %rsi
  jmp nat_sub__alone4_t⸩

/-- `nat_sub__alone4:` (13 instructions). -/
def b5 : Program := ⸨prog|
nat_sub__alone4:
  movq (%rdi,%r10,8),%rax
  sbbq $0,%rax
  movq %rax,(%r8,%r10,8)
  movq 8(%rdi,%r10,8),%rax
  sbbq $0,%rax
  movq %rax,8(%r8,%r10,8)
  movq 16(%rdi,%r10,8),%rax
  sbbq $0,%rax
  movq %rax,16(%r8,%r10,8)
  movq 24(%rdi,%r10,8),%rax
  sbbq $0,%rax
  movq %rax,24(%r8,%r10,8)
  leaq 4(%r10),%r10⸩

/-- `nat_sub__alone4_t:` (3 instructions). -/
def b6 : Program := ⸨prog|
nat_sub__alone4_t:
  decq %rsi
  jne nat_sub__alone4
  incq %r11⸩

/-- `nat_sub__alone_l:` (7 instructions). -/
def b7 : Program := ⸨prog|
nat_sub__alone_l:
  decq %r11
  je nat_sub__end
  movq (%rdi,%r10,8),%rax
  sbbq $0,%rax
  movq %rax,(%r8,%r10,8)
  incq %r10
  jmp nat_sub__alone_l⸩

/-- `nat_sub__end:` (2 instructions). -/
def b8 : Program := ⸨prog|
nat_sub__end:
  jb nat_sub__zero
  movq %r10,%rax⸩

/-- `nat_sub__strip:` (6 instructions). -/
def b9 : Program := ⸨prog|
nat_sub__strip:
  testq %rax,%rax
  je nat_sub__done
  cmpq $0,-8(%r8,%rax,8)
  jne nat_sub__done
  decq %rax
  jmp nat_sub__strip⸩

/-- `nat_sub__done:` (1 instruction). -/
def b10 : Program := ⸨prog|
nat_sub__done:
  retq⸩

/-- `nat_sub__zero:` (2 instructions). -/
def b11 : Program := ⸨prog|
nat_sub__zero:
  xorl %eax,%eax
  retq⸩

/-- `nat_sub__nofit:` (2 instructions). -/
def b12 : Program := ⸨prog|
nat_sub__nofit:
  movq $-1,%rax
  retq⸩

/-- `nat_sub`: its blocks in the order of the file. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

/-! ## The words of the loop -/

/-- Word `i` of the difference. -/
def subW (A B : List (BitVec 64)) (i : Nat) : BitVec 64 := A.getD i 0#64 - B.getD i 0#64 - BitVec.ofNat 64 (subLoop A B i).2.toNat

theorem subLoop_one (A B : List (BitVec 64)) (i : Nat) : (subLoop A B (i + 1)).1 = (subLoop A B i).1 ++ [subW A B i] := rfl

theorem subLoop_four (A B : List (BitVec 64)) (i : Nat) :
    (subLoop A B (i + 4)).1 = (subLoop A B i).1 ++ [subW A B i, subW A B (i + 1), subW A B (i + 2), subW A B (i + 3)] := by
  rw [subLoop_one, subLoop_one, subLoop_one, subLoop_one]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- `sbbq B[i]` on `A[i]` with the borrow of `i` words: the word. -/
theorem step_val (A B : List (BitVec 64)) (i : Nat) : A.getD i 0#64 - B.getD i 0#64 - BitVec.ofNat 64 (subLoop A B i).2.toNat = subW A B i := rfl

/-- The same: the borrow out. -/
theorem step_cf (A B : List (BitVec 64)) (i : Nat) :
    (X86WP.Flags.sbb (w := .W64) (A.getD i 0#64) (B.getD i 0#64) (subLoop A B i).2).cf = (subLoop A B (i + 1)).2 := by
  rw [sbb_cf]; rfl

/-! ## The counters -/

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

/-! ## The cut table -/

inductive Cut | entry | four | rest | alone4 | alone | strip

variable [XHost]

/-- What holds at the four loops' heads: the buffers, and the borrow of `r10` words in CF. -/
def Regs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pa ∧ s.regs.rdx.toBitVec = x.pb ∧ s.regs.r8.toBitVec = x.po ∧
  x.b.length ≤ x.a.length ∧ x.a.length ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
  s.status.cf = (subLoop x.a x.b s.regs.r10.toBitVec.toNat).2 ∧ Acc x s

/-- The return cell, the arrays at the registers' addresses, the out buffer with the loop's words in front. -/
def Mem (x : Args) (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 0 ∗
    (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.b) ∗
      (s.regs.r8.toBitVec ↦₆₄* ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat))) ∗ R)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_sub"
    | .four => "nat_sub__four"
    | .rest => "nat_sub__rest_l"
    | .alone4 => "nat_sub__alone4_t"
    | .alone => "nat_sub__alone_l"
    | .strip => "nat_sub__strip"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natSubC.args x s ∧ natSubC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .four => fun s => Regs x t s ∧ 1 ≤ s.regs.r9.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + 4 * s.regs.r9.toBitVec.toNat + s.regs.rcx.toBitVec.toNat = x.b.length ∧
        x.b.length + 4 * s.regs.rsi.toBitVec.toNat + s.regs.r11.toBitVec.toNat = x.a.length
    | .rest => fun s => Regs x t s ∧ 1 ≤ s.regs.rcx.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + s.regs.rcx.toBitVec.toNat = x.b.length + 1 ∧
        x.b.length + 4 * s.regs.rsi.toBitVec.toNat + s.regs.r11.toBitVec.toNat = x.a.length
    | .alone4 => fun s => Regs x t s ∧ 1 ≤ s.regs.rsi.toBitVec.toNat ∧ x.b.length ≤ s.regs.r10.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + 4 * s.regs.rsi.toBitVec.toNat + s.regs.r11.toBitVec.toNat = x.a.length + 4
    | .alone => fun s => Regs x t s ∧ 1 ≤ s.regs.r11.toBitVec.toNat ∧ x.b.length ≤ s.regs.r10.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + s.regs.r11.toBitVec.toNat = x.a.length + 1
    | .strip => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.r8.toBitVec = x.po ∧ x.b.length ≤ x.a.length ∧ x.a.length ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
        (subLoop x.a x.b x.a.length).2 = false ∧ s.regs.rax.toBitVec.toNat ≤ x.a.length ∧
        X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        ∀ j, s.regs.rax.toBitVec.toNat ≤ j → j < x.a.length →
          ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length).getD j 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natSubC.pre x t.noMem ∗ R))
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗
          (s.regs.r8.toBitVec ↦₆₄* ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length))) ∗ R))
    | .four | .rest | .alone4 | .alone => fun s => SepProp.Satisfies (Mem x R ra s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .four => fun s => 8 * (x.a.length - s.regs.r10.toBitVec.toNat) + 2 ^ 54 + 7
    | .rest => fun s => 8 * (x.a.length - s.regs.r10.toBitVec.toNat) + 2 ^ 54 + 5
    | .alone4 => fun s => 8 * (x.a.length - s.regs.r10.toBitVec.toNat) + 2 ^ 54 + 3
    | .alone => fun s => 8 * (x.a.length - s.regs.r10.toBitVec.toNat) + 2 ^ 54 + 1
    | .strip => fun s => s.regs.rax.toBitVec.toNat

set_option maxHeartbeats 4000000 in
/-- `nat_sub__four`: four words of both. -/
theorem r_four {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .four := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, hcf, hrA, hrB, hwO, hrS⟩, h9, hm4, hn4⟩ := hpre
  have hl := subLoop_length x.a x.b s.regs.r10.toBitVec.toNat
  have hlenO : s.regs.r10.toBitVec.toNat + 4 ≤
      ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_drop, hl]; omega
  have hlenN : s.regs.r10.toBitVec.toNat + 4 ≤
      ((subLoop x.a x.b (s.regs.r10.toBitVec.toNat + 4)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 4)).length := by
    simp only [List.length_append, List.length_drop, subLoop_length]; omega
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := four_toNat (by omega)
  have hiA : s.regs.r10.toBitVec.toNat + 4 ≤ x.a.length := by omega
  have hiB : s.regs.r10.toBitVec.toNat + 4 ≤ x.b.length := by omega
  have h9d := dec_toNat h9
  have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := inc_toNat (by omega)
  have c1 := step_cf x.a x.b s.regs.r10.toBitVec.toNat
  have c2 := step_cf x.a x.b (s.regs.r10.toBitVec.toNat + 1)
  have c3 := step_cf x.a x.b (s.regs.r10.toBitVec.toNat + 2)
  have c4 := step_cf x.a x.b (s.regs.r10.toBitVec.toNat + 3)
  have v1 := step_val x.a x.b s.regs.r10.toBitVec.toNat
  have v2 := step_val x.a x.b (s.regs.r10.toBitVec.toNat + 1)
  have v3 := step_val x.a x.b (s.regs.r10.toBitVec.toNat + 2)
  have v4 := step_val x.a x.b (s.regs.r10.toBitVec.toNat + 3)
  simp only [Mem]
  rw [wordsRO_four _ s.regs.r10.toBitVec x.a hiA, wordsRO_four _ s.regs.r10.toBitVec x.b hiB,
    words_four _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, old_drop4 hl]
  xrun hk
  ·
    rename_i hne
    have h9n := ne_zero_toNat hne
    rw [h9d] at h9n
    xcut .four
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, hn4⟩
      · simp only [dec_cf, hi4, hcf, c1, c2, c3, c4]
      · show 1 ≤ (s.regs.r9.toBitVec - 1#64).toNat; rw [h9d]; omega
      · show (s.regs.r10.toBitVec + 4#64).toNat + 4 * (s.regs.r9.toBitVec - 1#64).toNat + _ = _; rw [h9d, hi4]; omega
    · simp only [Mem]
      simp only [hcf, c1, c2, c3, v1, v2, v3, v4] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec x.a hiA, wordsRO_four _ s.regs.r10.toBitVec x.b hiB,
        words_four _ s.regs.r10.toBitVec _ hlenN, subLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega
  ·
    rename_i heq
    have h90 := eq_zero_toNat heq
    rw [h9d] at h90
    xcut .rest
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, hn4⟩
      · simp only [inc_cf, dec_cf, hi4, hcf, c1, c2, c3, c4]
      · show 1 ≤ (s.regs.rcx.toBitVec + 1#64).toNat; rw [hcx1]; omega
      · show (s.regs.r10.toBitVec + 4#64).toNat + (s.regs.rcx.toBitVec + 1#64).toNat = _; rw [hcx1, hi4]; omega
    · simp only [Mem]
      simp only [hcf, c1, c2, c3, v1, v2, v3, v4] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec x.a hiA, wordsRO_four _ s.regs.r10.toBitVec x.b hiB,
        words_four _ s.regs.r10.toBitVec _ hlenN, subLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega

set_option maxHeartbeats 4000000 in
/-- `nat_sub__rest_l`: one word of both; at the end the first number's own words. -/
theorem r_rest {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .rest := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, hcf, hrA, hrB, hwO, hrS⟩, h1, hm4, hn4⟩ := hpre
  have hd := dec_toNat h1
  have hsi1 : (s.regs.rsi.toBitVec + 1#64).toNat = s.regs.rsi.toBitVec.toNat + 1 := inc_toNat (by omega)
  have hl := subLoop_length x.a x.b s.regs.r10.toBitVec.toNat
  have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := inc_toNat (by omega)
  simp only [Mem]
  xrun hk
  rotate_left
  ·
    rename_i heq
    have h0 := eq_zero_toNat heq
    rw [hd] at h0
    xcut .alone4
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
    have hiA : s.regs.r10.toBitVec.toNat < x.a.length := by omega
    have hiB : s.regs.r10.toBitVec.toNat < x.b.length := by omega
    have hlenO : s.regs.r10.toBitVec.toNat <
        ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, hl]; omega
    have hlenN : s.regs.r10.toBitVec.toNat <
        ((subLoop x.a x.b (s.regs.r10.toBitVec.toNat + 1)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, List.length_drop, subLoop_length]; omega
    have c1 := step_cf x.a x.b s.regs.r10.toBitVec.toNat
    have v1 := step_val x.a x.b s.regs.r10.toBitVec.toNat
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hiA, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b hiB,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, out_drop _ _ hl]
    xrun hk
    xcut .rest
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, hn4⟩
      · simp only [inc_cf, dec_cf, hi1, hcf, c1]
      · show 1 ≤ (s.regs.rcx.toBitVec - 1#64).toNat; rw [hd]; omega
      · show (s.regs.r10.toBitVec + 1#64).toNat + (s.regs.rcx.toBitVec - 1#64).toNat = _; rw [hd, hi1]; omega
    · simp only [Mem]
      simp only [dec_cf, hcf, v1] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hiA, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b hiB,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenN, subLoop_one, new_take _ _ _ hl, new_getD _ _ _ hl, new_drop _ _ _ hl]
      xsep hm
    · rw [hi1]; omega

set_option maxHeartbeats 4000000 in
/-- `nat_sub__alone4_t`: four words of the first number, the borrow taken off the first of them. -/
theorem r_alone4 {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .alone4 := by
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
    have hiA : s.regs.r10.toBitVec.toNat + 4 ≤ x.a.length := by omega
    have hl := subLoop_length x.a x.b s.regs.r10.toBitVec.toNat
    have hlenO : s.regs.r10.toBitVec.toNat + 4 ≤
        ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, hl]; omega
    have hlenN : s.regs.r10.toBitVec.toNat + 4 ≤
        ((subLoop x.a x.b (s.regs.r10.toBitVec.toNat + 4)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 4)).length := by
      simp only [List.length_append, List.length_drop, subLoop_length]; omega
    have b0 : x.b.getD (s.regs.r10.toBitVec.toNat) 0#64 = 0#64 := getD_eq_zero_of_le _ (by omega)
    have b1 : x.b.getD (s.regs.r10.toBitVec.toNat + 1) 0#64 = 0#64 := getD_eq_zero_of_le _ (by omega)
    have b2 : x.b.getD (s.regs.r10.toBitVec.toNat + 2) 0#64 = 0#64 := getD_eq_zero_of_le _ (by omega)
    have b3 : x.b.getD (s.regs.r10.toBitVec.toNat + 3) 0#64 = 0#64 := getD_eq_zero_of_le _ (by omega)
    have c1 := step_cf x.a x.b s.regs.r10.toBitVec.toNat
    have c2 := step_cf x.a x.b (s.regs.r10.toBitVec.toNat + 1)
    have c3 := step_cf x.a x.b (s.regs.r10.toBitVec.toNat + 2)
    have c4 := step_cf x.a x.b (s.regs.r10.toBitVec.toNat + 3)
    have v1 := step_val x.a x.b s.regs.r10.toBitVec.toNat
    have v2 := step_val x.a x.b (s.regs.r10.toBitVec.toNat + 1)
    have v3 := step_val x.a x.b (s.regs.r10.toBitVec.toNat + 2)
    have v4 := step_val x.a x.b (s.regs.r10.toBitVec.toNat + 3)
    rw [b0] at c1 v1; rw [b1] at c2 v2; rw [b2] at c3 v3; rw [b3] at c4 v4
    rw [BitVec.sub_zero] at v1 v2 v3 v4
    rw [wordsRO_four _ s.regs.r10.toBitVec x.a hiA, words_four _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, old_drop4 hl]
    xrun hk
    xcut .alone4
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · simp only [dec_cf, hi4, hcf, c1, c2, c3, c4]
      · show 1 ≤ (s.regs.rsi.toBitVec - 1#64).toNat; rw [hd]; omega
      · show _ ≤ (s.regs.r10.toBitVec + 4#64).toNat; rw [hi4]; omega
      · show (s.regs.r10.toBitVec + 4#64).toNat + 4 * (s.regs.rsi.toBitVec - 1#64).toNat + _ = _; rw [hd, hi4]; omega
    · simp only [Mem]
      simp only [dec_cf, hcf, c1, c2, c3, v1, v2, v3, v4] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec x.a hiA,
        words_four _ s.regs.r10.toBitVec _ hlenN, subLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]
      xsep hm
    · rw [hi4]; omega
  ·
    rename_i heq
    have h0 := eq_zero_toNat heq
    rw [hd] at h0
    xcut .alone
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, hBi, ?_⟩
      · simp only [inc_cf, dec_cf, hcf]
      · show 1 ≤ (s.regs.r11.toBitVec + 1#64).toNat; rw [hr11]; omega
      · show s.regs.r10.toBitVec.toNat + (s.regs.r11.toBitVec + 1#64).toNat = _; rw [hr11]; omega
    · simp only [Mem]; xsep hm
    · omega

set_option maxHeartbeats 4000000 in
/-- `nat_sub__alone_l`: one word of the first number; at the end the borrow out. -/
theorem r_alone {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .alone := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, hcf, hrA, hrB, hwO, hrS⟩, h1, hBi, hn4⟩ := hpre
  have hd := dec_toNat h1
  have hl := subLoop_length x.a x.b s.regs.r10.toBitVec.toNat
  have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := inc_toNat (by omega)
  simp only [Mem]
  xrun hk
  ·
    rename_i hne
    have h0 := ne_zero_toNat hne
    rw [hd] at h0
    have hiA : s.regs.r10.toBitVec.toNat < x.a.length := by omega
    have hlenO : s.regs.r10.toBitVec.toNat < ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, hl]; omega
    have hlenN : s.regs.r10.toBitVec.toNat < ((subLoop x.a x.b (s.regs.r10.toBitVec.toNat + 1)).1 ++ x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, List.length_drop, subLoop_length]; omega
    have b0 : x.b.getD (s.regs.r10.toBitVec.toNat) 0#64 = 0#64 := getD_eq_zero_of_le _ (by omega)
    have c1 := step_cf x.a x.b s.regs.r10.toBitVec.toNat
    have v1 := step_val x.a x.b s.regs.r10.toBitVec.toNat
    rw [b0] at c1 v1
    rw [BitVec.sub_zero] at v1
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hiA, ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO, out_take _ _ hl, out_drop _ _ hl]
    xrun hk
    xcut .alone
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hBA, hAo, ho, ?_, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · simp only [inc_cf, dec_cf, hi1, hcf, c1]
      · show 1 ≤ (s.regs.r11.toBitVec - 1#64).toNat; rw [hd]; omega
      · show _ ≤ (s.regs.r10.toBitVec + 1#64).toNat; rw [hi1]; omega
      · show (s.regs.r10.toBitVec + 1#64).toNat + (s.regs.r11.toBitVec - 1#64).toNat = _; rw [hd, hi1]; omega
    · simp only [Mem]
      simp only [dec_cf, hcf, v1] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hiA,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenN, subLoop_one, new_take _ _ _ hl, new_getD _ _ _ hl, new_drop _ _ _ hl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i heq hc
    have h0 := eq_zero_toNat heq
    rw [hd] at h0
    have hin : s.regs.r10.toBitVec.toNat = x.a.length := by omega
    rw [c_dec, hcf, hin] at hc
    xcut .strip
    · refine ⟨hsp, hsaved, hdf, hkept, hr8, hBA, hAo, ho, hc, Nat.le_of_eq hin, hwO, hrS, fun j h1 h2 => ?_⟩
      have h1' : s.regs.r10.toBitVec.toNat ≤ j := h1
      omega
    · rw [hdi, hdx, hin] at hm
      xsep hm
    · show s.regs.r10.toBitVec.toNat < _
      omega
  ·
    have h0 := eq_zero_toNat (show s.regs.r11.toBitVec - 1#64 = 0#64 by assumption)
    have hc : CondCode.interp .c (X86WP.Flags.dec s.regs.r11.toBitVec s.status.cf) = true := by assumption
    rw [hd] at h0
    have hin : s.regs.r10.toBitVec.toNat = x.a.length := by omega
    rw [c_dec, hcf, hin] at hc
    xend
    rw [hdi, hdx, hr8, hsp, hin] at hm
    rw [hin] at hl
    refine ns_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine result_zero x _ (by omega) (Nat.le_of_lt (subLoop_exit_borrow _ _ _ (Nat.le_refl _) hBA hc)) ?_ (List.drop_left' hl)
    rw [List.length_append, List.length_drop, hl]; omega

set_option maxHeartbeats 4000000 in
/-- The entry: the room, the lengths compared, the four counts. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53, hca, hcb⟩, ⟨hra, hrb, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [natSubC] at hmem
  have fin : s.regs.r9.toBitVec.ult s.regs.rsi.toBitVec = decide (x.o.length < x.a.length) := by rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)]
  have les : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = decide (x.a.length < x.b.length) := by rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)]
  xrun hk
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have hfit : s.regs.r9.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    have hne : (s.regs.rcx.toBitVec >>> 2 == 0#64) = false := by assumption
    rw [les] at hge; rw [fin] at hfit
    simp only [decide_eq_false_iff_not] at hge hfit
    obtain ⟨e1, e2, e3, e4⟩ := counts (n := x.a.length) (m := x.b.length) (by omega) (by omega)
    rw [← hsi, ← hcx] at e1 e2; rw [← hcx] at e3 e4
    have h0 := ne_zero_toNat hne
    rw [e3] at h0
    xcut .four
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, by omega, by omega, ho53, rfl, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · show 1 ≤ (s.regs.rcx.toBitVec >>> 2).toNat; rw [e3]; omega
      · show 0 + 4 * (s.regs.rcx.toBitVec >>> 2).toNat + (s.regs.rcx.toBitVec &&& 3#64).toNat = x.b.length; rw [e3, e4]; omega
      · show x.b.length + 4 * ((s.regs.rsi.toBitVec - s.regs.rcx.toBitVec) >>> 2).toNat + (s.regs.rsi.toBitVec - s.regs.rcx.toBitVec &&& 3#64).toNat = x.a.length; rw [e1, e2]; omega
    · simp only [Mem]
      show m ⊨ _ ∗ _ ∗ ((_ ∗ _ ∗ (_ ↦₆₄* x.o)) ∗ R)
      simp only [natSubC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
    · show 8 * (x.a.length - 0) + 2 ^ 54 + 7 < 2 ^ 64; omega
  ·
    have hfit : s.regs.r9.toBitVec.ult s.regs.rsi.toBitVec = true := by assumption
    rw [fin, decide_eq_true_eq] at hfit
    xend
    rw [hsp] at hm
    exact ns_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (result_nofit x hfit) hm
  ·
    have hlt : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hfit : s.regs.r9.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    rw [les, decide_eq_true_eq] at hlt; rw [fin, decide_eq_false_iff_not] at hfit
    xend
    rw [hsp] at hm
    exact ns_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_zero x x.o hfit (Nat.le_of_lt (natOfWords_lt_of_length_lt _ _ hcb hlt)) rfl rfl) hm
  ·
    have hge : s.regs.rsi.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have hfit : s.regs.r9.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    have heq : s.regs.rcx.toBitVec >>> 2 = 0#64 := by assumption
    rw [les] at hge; rw [fin] at hfit
    simp only [decide_eq_false_iff_not] at hge hfit
    obtain ⟨e1, e2, e3, e4⟩ := counts (n := x.a.length) (m := x.b.length) (by omega) (by omega)
    rw [← hsi, ← hcx] at e1 e2; rw [← hcx] at e3 e4
    have h0 := eq_zero_toNat heq
    rw [e3] at h0
    xcut .rest
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, by omega, by omega, ho53, rfl, hrA, hrB, hwO, hrS⟩, ?_, ?_, ?_⟩
      · show 1 ≤ ((s.regs.rcx.toBitVec &&& 3#64) + 1#64).toNat; rw [inc_toNat (by rw [e4]; omega)]; omega
      · show 0 + ((s.regs.rcx.toBitVec &&& 3#64) + 1#64).toNat = x.b.length + 1; rw [inc_toNat (by rw [e4]; omega), e4]; omega
      · show x.b.length + 4 * ((s.regs.rsi.toBitVec - s.regs.rcx.toBitVec) >>> 2).toNat + (s.regs.rsi.toBitVec - s.regs.rcx.toBitVec &&& 3#64).toNat = x.a.length; rw [e1, e2]; omega
    · simp only [Mem]
      show m ⊨ _ ∗ _ ∗ ((_ ∗ _ ∗ (_ ↦₆₄* x.o)) ∗ R)
      simp only [natSubC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
    · show 8 * (x.a.length - 0) + 2 ^ 54 + 5 < 2 ^ 64; omega

/-- The loop that takes zero words off the top. -/
theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hr8, hBA, hAo, ho, hc, hr, hwO, hrS, hz⟩ := hpre
  have hl := subLoop_length x.a x.b x.a.length
  have hL : ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length).length = x.o.length := by
    rw [List.length_append, List.length_drop, hl]; omega
  xrun hk
  ·
    rename_i hnz
    have hpos : 1 ≤ s.regs.rax.toBitVec.toNat := by
      have : s.regs.rax.toBitVec ≠ 0#64 := by simpa using hnz
      have h0 : s.regs.rax.toBitVec.toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    rw [words_split_top _ s.regs.rax.toBitVec _ hpos (by omega)]
    have hdec : (s.regs.rax.toBitVec - 1#64).toNat = s.regs.rax.toBitVec.toNat - 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      rename_i h0
      xcut .strip
      · refine ⟨hsp, hsaved, hdf, hkept, hr8, hBA, hAo, ho, hc, by rw [hdec]; omega, hwO, hrS, ?_⟩
        rw [hdec]
        exact strip_step _ (by omega) hz h0
      · rw [words_split_top _ s.regs.rax.toBitVec _ hpos (by omega)]
        xsep hm
      · rw [hdec]; omega
    ·
      rename_i hne
      xend
      rw [← words_split_top _ s.regs.rax.toBitVec _ hpos (by omega), hr8, hsp] at hm
      refine ns_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      refine result_strip x _ hAo hBA hc hr hz (Or.inr ?_)
      simpa using hne
  ·
    rename_i h0
    xend
    rw [hr8, hsp] at hm
    refine ns_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine result_strip x _ hAo hBA hc hr hz (Or.inl ?_)
    show s.regs.rax.toBitVec.toNat = 0
    rw [h0]; rfl

/-- **`nat_sub` meets its contract** at every placement of its code. -/
theorem nat_sub_meets_code {k : Nat} (hk : XInfixAt code k) : natSubC.Meets 0 (Kraken.Labels.label! "nat_sub") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .four => r_four hk x R ra t | .rest => r_rest hk x R ra t | .alone4 => r_alone4 hk x R ra t
         | .alone => r_alone hk x R ra t | .strip => r_strip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Nat.Sub
