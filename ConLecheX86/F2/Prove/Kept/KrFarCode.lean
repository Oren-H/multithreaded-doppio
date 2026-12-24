import ConLecheX86.F2.Prove.Kept.KrFar
import ConLecheX86.Prove.Kept.LmGet
import ConLecheX86Text.Version37
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Kept.KrFar

def b0 : Program := ⸨prog|
kr_far:
  pushq %rcx
  pushq %rdx
  pushq %r10
  movq %rdi, %rdx
  movl $64, %r10d⸩

def b1 : Program := ⸨prog|
kr_far__place:
  imulq $-1640531535, %rdx, %rdx
  movq %rdx, %rax
  shrq $17, %rax
  andq %r9, %rax
  andq $-128, %rax⸩

def b2 : Program := ⸨prog|
kr_far__look:
  movl (%r8,%rax), %ecx
  testl %ecx, %ecx
  je kr_far__ret
  cmpl %edi, %ecx
  je kr_far__ret
  addq $8, %rax
  testb $127, %al
  jne kr_far__look
  subl $1, %r10d
  jne kr_far__place⸩

def b3 : Program := ⸨prog|
kr_far__on:
  andq %r9, %rax
  movl (%r8,%rax), %ecx
  testl %ecx, %ecx
  je kr_far__ret
  cmpl %edi, %ecx
  je kr_far__ret
  addq $8, %rax
  jmp kr_far__on⸩

def b4 : Program := ⸨prog|
kr_far__ret:
  popq %r10
  popq %rdx
  popq %rcx
  retq⸩

/-- The leaf. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- `kr_far_t1m`: the leaf, asked with a table's first byte and mask. -/
def doorT1M : Program := ⸨prog|
kr_far_t1m:
  pushq %r8
  pushq %r9
  subq $8, %rsp
  movq 1536(%r14), %r8
  movq 1544(%r14), %r9
  callq kr_far
  addq $8, %rsp
  popq %r9
  popq %r8
  retq⸩

/-- `kr_far_t2m`: the leaf, asked with a table's first byte and mask. -/
def doorT2M : Program := ⸨prog|
kr_far_t2m:
  pushq %r8
  pushq %r9
  subq $8, %rsp
  movq 1496(%r14), %r8
  movq 1504(%r14), %r9
  callq kr_far
  addq $8, %rsp
  popq %r9
  popq %r8
  retq⸩

/-- `kr_far_x`: the leaf, asked with a table's first byte and mask. -/
def doorX : Program := ⸨prog|
kr_far_x:
  pushq %r8
  pushq %r9
  subq $8, %rsp
  movq 880(%r14), %r8
  movq 560(%r14), %r9
  callq kr_far
  addq $8, %rsp
  popq %r9
  popq %r8
  retq⸩

theorem code_eq_text : code ++ doorT1M ++ doorT2M ++ doorX = ConLecheX86.Text.Version37.fn.kr_far := by rfl

/-- A call: the table's words, their number `2 ^ m`, the node. -/
structure Args where
  ws : List (BitVec 64)
  m : Nat
  h : Nat

/-- The key at a place. -/
def key (ws : List (BitVec 64)) (p : Nat) : Nat := ((ws.getD p 0#64).setWidth 32).toNat

/-- The walk ends at this place. -/
def Stop (x : Args) (i : Nat) : Prop := key x.ws (farAt x.m x.h i) = 0 ∨ key x.ws (farAt x.m x.h i) = x.h

/-- The registers that a caller finds again. -/
def KeptR (t s : MachineData) : Prop :=
  s.regs.rcx = t.regs.rcx ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

variable [XHost]

/-- **The contract of `kr_far`.** -/
def krFarC : Contract Args where
  pre x t := t.regs.r8.toBitVec ↦₆₄* x.ws
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ 4 ≤ x.m ∧ x.m ≤ 31 ∧ x.ws.length = 2 ^ x.m ∧ t.regs.r9.toBitVec.toNat = (2 ^ x.m - 1) * 8 ∧
    ∃ p, p < 2 ^ x.m ∧ key x.ws p = 0
  post x t s := ⌜(∃ i, Stop x i ∧ (∀ j, j < i → ¬ Stop x j) ∧ s.regs.rax.toBitVec.toNat = 8 * farAt x.m x.h i) ∧ KeptR t s⌝ ∗ (t.regs.r8.toBitVec ↦₆₄* x.ws)
  acc x t := RdOK t.regs.r8.toBitVec (8 * x.ws.length)

/-! ## Words -/

omit [XHost] in
theorem mulK_zero {h : Nat} (hh : h < 2 ^ 32) : mulK h 0 = h := by
  unfold mulK; rw [Nat.pow_zero, Nat.mul_one]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh (by decide))

omit [XHost] in
theorem mul_word {v : BitVec 64} {h k : Nat} (hv : v.toNat = mulK h k) : (v * 18446744072069020081#64).toNat = mulK h (k + 1) := by
  rw [BitVec.toNat_mul, hv, mulK_succ]; rfl

omit [XHost] in
theorem low7 (v : BitVec 64) : (BitVec.setWidth 8 v &&& 127#8).toNat = v.toNat % 128 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (127#8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

omit [XHost] in
theorem count_word {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64) : (BitVec.setWidth 32 (BitVec.ofNat 64 n) - 1#32).toNat = n - 1 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

/-! ## The cuts -/

inductive Cut | entry | place (k : Nat) | look (i : Nat) | on (i : Nat) | ret (i : Nat)

/-- What holds at every label behind the pushes. -/
def Com (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
    s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r11 = t.regs.r11

/-- The memory behind the pushes. -/
def FMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r10.toBitVec) ∗ (t.regs.r8.toBitVec ↦₆₄* x.ws) ∗ R

/-- `Z`: a step at which the walk ends; the measure counts the steps to it. -/
def cuts (Z : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_far" | .place _ => "kr_far__place" | .look _ => "kr_far__look" | .on _ => "kr_far__on" | .ret _ => "kr_far__ret"
  pre
    | .entry => fun s => s = { t with dmem := s.dmem }
    | .place k => fun s => Com t s ∧ k < 64 ∧ s.regs.rdx.toBitVec.toNat = mulK x.h k ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (64 - k) ∧ ∀ j, j < 16 * k → ¬ Stop x j
    | .look i => fun s => Com t s ∧ i < 1024 ∧ s.regs.rdx.toBitVec.toNat = mulK x.h (i / 16 + 1) ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (64 - i / 16) ∧
        s.regs.rax.toBitVec.toNat = 8 * farAt x.m x.h i ∧ ∀ j, j < i → ¬ Stop x j
    | .on i => fun s => Com t s ∧ 1024 ≤ i ∧ (s.regs.rax.toBitVec &&& s.regs.r9.toBitVec).toNat = 8 * farAt x.m x.h i ∧ ∀ j, j < i → ¬ Stop x j
    | .ret i => fun s => Com t s ∧ s.regs.rax.toBitVec.toNat = 8 * farAt x.m x.h i ∧ Stop x i ∧ ∀ j, j < i → ¬ Stop x j
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗
        ((t.regs.r8.toBitVec ↦₆₄* x.ws) ∗ R))
    | .place _ | .look _ | .on _ | .ret _ => fun _ => SepProp.Satisfies (FMem x R ra t)
  meas
    | .entry => fun _ => 3 * Z + 4
    | .place k => fun _ => 3 * (Z - 16 * k) + 3
    | .look i | .on i => fun _ => 3 * (Z - i) + 2
    | .ret _ => fun _ => 0

/-- What the walk knows of its call. -/
structure Ok (x : Args) (t : MachineData) (Z : Nat) : Prop where
  hdi : t.regs.rdi.toBitVec.toNat = x.h
  hh : x.h < 2 ^ 32
  m4 : 4 ≤ x.m
  m31 : x.m ≤ 31
  len : x.ws.length = 2 ^ x.m
  mask : t.regs.r9.toBitVec.toNat = (2 ^ x.m - 1) * 8
  z : Stop x Z
  acc : RdOK t.regs.r8.toBitVec (8 * x.ws.length)
  stk : StackOK 24 t
  hdf : t.df = false

omit [XHost] in
/-- A step that has not ended the walk lies before the end. -/
theorem before {x : Args} {Z i : Nat} (hZ : Stop x Z) (h : ∀ j, j < i → ¬ Stop x j) (hi : ¬ Stop x i) : i < Z := by
  rcases Nat.lt_trichotomy i Z with h1 | h1 | h1
  · exact h1
  · exact absurd (h1 ▸ hZ) hi
  · exact absurd hZ (h Z h1)

omit [XHost] in
theorem upto {x : Args} {i : Nat} (h : ∀ j, j < i → ¬ Stop x j) (hi : ¬ Stop x i) : ∀ j, j < i + 1 → ¬ Stop x j := fun j hj => by
  rcases Nat.lt_or_ge j i with h1 | h1
  · exact h j h1
  · rw [show j = i by lia]; exact hi

/-! ## What a look says -/

section
variable {x : Args} {i : Nat} {A c : BitVec 64}

omit [XHost] in
theorem look_key (hA : A.toNat = 8 * farAt x.m x.h i) : (BitVec.setWidth 32 (x.ws.getD (A.toNat / 8) 0#64)).toNat = key x.ws (farAt x.m x.h i) := by
  rw [hA, Nat.mul_div_cancel_left _ (by decide)]; rfl

omit [XHost] in
theorem stop_zero (hA : A.toNat = 8 * farAt x.m x.h i) (h0 : BitVec.setWidth 32 (x.ws.getD (A.toNat / 8) 0#64) = 0#32) : Stop x i :=
  .inl (by rw [← look_key hA, h0]; rfl)

omit [XHost] in
theorem low_key (hc : c.toNat = x.h) (hh : x.h < 2 ^ 32) : (BitVec.setWidth 32 c).toNat = x.h := by
  rw [BitVec.toNat_setWidth, hc]; exact Nat.mod_eq_of_lt hh

omit [XHost] in
theorem stop_key (hA : A.toNat = 8 * farAt x.m x.h i) (hc : c.toNat = x.h) (hh : x.h < 2 ^ 32)
    (h1 : BitVec.setWidth 32 (x.ws.getD (A.toNat / 8) 0#64) = BitVec.setWidth 32 c) : Stop x i :=
  .inr (by rw [← look_key hA, h1, low_key hc hh])

omit [XHost] in
theorem stop_not (hA : A.toNat = 8 * farAt x.m x.h i) (hc : c.toNat = x.h) (hh : x.h < 2 ^ 32)
    (h0 : (BitVec.setWidth 32 (x.ws.getD (A.toNat / 8) 0#64) == 0#32) = false)
    (h1 : (BitVec.setWidth 32 (x.ws.getD (A.toNat / 8) 0#64) == BitVec.setWidth 32 c) = false) : ¬ Stop x i := by
  rw [beq_eq_false_iff_ne] at h0 h1
  rintro (h | h)
  · exact h0 (BitVec.eq_of_toNat_eq (by rw [look_key hA, h]; rfl))
  · exact h1 (BitVec.eq_of_toNat_eq (by rw [look_key hA, h, low_key hc hh]))

omit [XHost] in
/-- One place further. -/
theorem next_word (hA : A.toNat = 8 * farAt x.m x.h i) (h4 : 4 ≤ x.m) (h31 : x.m ≤ 31) : (A + 8#64).toNat = 8 * (farAt x.m x.h i + 1) := by
  have h1 := far_lt h4 x.h i
  have h2 : 2 ^ x.m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) h31
  rw [BitVec.toNat_add, hA, show (8#64).toNat = 8 from rfl]
  lia

omit [XHost] in
/-- The number of the rounds left, one less. -/
theorem count_next {r : BitVec 64} {n : Nat} (hr : r = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hr, count_word h1 h2, BitVec.toNat_ofNat]

end

section
variable {Z : Nat} {x : Args} {R : SepProp} {ra : Int64} {t s : MachineData} {A C D E : BitVec 64} {f : StatusFlags} {dm : DataMem} {i : Nat}

omit [XHost] in
theorem Com.step (h : Com t s) :
    Com t { regs := { s.regs with rax := ⟨A⟩, rcx := ⟨C⟩, rdx := ⟨D⟩, r10 := ⟨E⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := h

omit [XHost] in
theorem at_place (h : Com t s) (hi : i < 64) (hD : D.toNat = mulK x.h i) (hE : E = BitVec.ofNat 64 (64 - i)) (hno : ∀ j, j < 16 * i → ¬ Stop x j) :
    (cuts Z x R ra t).pre (.place i)
      { regs := { s.regs with rax := ⟨A⟩, rcx := ⟨C⟩, rdx := ⟨D⟩, r10 := ⟨E⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := ⟨h.step, hi, hD, hE, hno⟩

omit [XHost] in
theorem at_look (h : Com t s) (hi : i < 1024) (hD : D.toNat = mulK x.h (i / 16 + 1)) (hE : E = BitVec.ofNat 64 (64 - i / 16))
    (hA : A.toNat = 8 * farAt x.m x.h i) (hno : ∀ j, j < i → ¬ Stop x j) :
    (cuts Z x R ra t).pre (.look i)
      { regs := { s.regs with rax := ⟨A⟩, rcx := ⟨C⟩, rdx := ⟨D⟩, r10 := ⟨E⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := ⟨h.step, hi, hD, hE, hA, hno⟩

omit [XHost] in
theorem at_on (h : Com t s) (hi : 1024 ≤ i) (hA : (A &&& s.regs.r9.toBitVec).toNat = 8 * farAt x.m x.h i) (hno : ∀ j, j < i → ¬ Stop x j) :
    (cuts Z x R ra t).pre (.on i)
      { regs := { s.regs with rax := ⟨A⟩, rcx := ⟨C⟩, rdx := ⟨D⟩, r10 := ⟨E⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := ⟨h.step, hi, hA, hno⟩

omit [XHost] in
theorem at_ret (h : Com t s) (hA : A.toNat = 8 * farAt x.m x.h i) (hst : Stop x i) (hno : ∀ j, j < i → ¬ Stop x j) :
    (cuts Z x R ra t).pre (.ret i)
      { regs := { s.regs with rax := ⟨A⟩, rcx := ⟨C⟩, rdx := ⟨D⟩, r10 := ⟨E⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := ⟨h.step, hA, hst, hno⟩

end

/-! ## The regions -/

section
variable {k : Nat} (hk : XInfixAt code k) {Z : Nat} {x : Args} {R : SepProp} {ra : Int64} {t : MachineData} (ok : Ok x t Z)
include hk ok

theorem r_entry {post : MachineState → Prop} : (cuts Z x R ra t).Region post .entry := by
  xenter hk
  obtain ⟨rg, z, st, df, dm⟩ := s
  obtain ⟨hsr, hsw⟩ := ok.stk
  have hdf := ok.hdf
  cases hpre
  have e24 : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 = memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 8#64) 8 := by
    rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + (8 + 8)) + BitVec.ofNat 64 8 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 16#64 + BitVec.ofNat 64 8 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [e24]
  xrun hk
  xcut (.place 0)
  case pre =>
    exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, Kept.intro, rfl, rfl, rfl, rfl, rfl⟩, by decide, by rw [mulK_zero ok.hh]; exact ok.hdi, by first | trivial | rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  case mem => unfold FMem; xsep hm
  case meas => show 3 * (Z - 16 * 0) + 3 < 3 * Z + 4; lia

theorem r_place {post : MachineState → Prop} (i : Nat) : (cuts Z x R ra t).Region post (.place i) := by
  xenter hk
  obtain ⟨hc, hi, hdx, h10, hno⟩ := hpre
  unfold FMem
  have h9 : s.regs.r9 = t.regs.r9 := hc.2.2.2.2.2.2.2.1
  have hd := mul_word hdx
  have ha := grp_word hd (mask := s.regs.r9.toBitVec) (by rw [h9]; exact ok.mask)
  rw [← far_group hi] at ha
  have e1 : 16 * i / 16 = i := by lia
  xrun hk
  refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.look (16 * i)) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
  case pre => exact at_look hc (by lia) (by rw [e1]; exact hd) (by rw [e1]; exact h10) ha hno
  case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; exact hm
  case meas => show 3 * (Z - 16 * i) + 2 < 3 * (Z - 16 * i) + 3; lia

theorem r_look {post : MachineState → Prop} (i : Nat) : (cuts Z x R ra t).Region post (.look i) := by
  xenter hk
  obtain ⟨hc, hi, hdx, h10, hax, hno⟩ := hpre
  have h8 : s.regs.r8 = t.regs.r8 := hc.2.2.2.2.2.2.1
  have h9 : s.regs.r9 = t.regs.r9 := hc.2.2.2.2.2.2.2.1
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hc.2.2.2.2.2.1]; exact ok.hdi
  have hacc := ok.acc
  unfold FMem
  have hlt := far_lt ok.m4 x.h i
  have hl : s.regs.rax.toBitVec.toNat / 8 < x.ws.length := by rw [hax, ok.len]; lia
  have h8m : s.regs.rax.toBitVec.toNat % 8 = 0 := by lia
  have hnx := next_word hax ok.m4 ok.m31
  have hmod := far_mod (m := x.m) (h := x.h) hi
  rw [← h8] at hacc ⊢
  xrun hk
  · rename_i _ h0
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.ret i) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact at_ret hc hax (stop_zero hax h0) hno
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 0 < 3 * (Z - i) + 2; lia
  · rename_i _ _ h1
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.ret i) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact at_ret hc hax (stop_key hax hdi ok.hh h1) hno
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 0 < 3 * (Z - i) + 2; lia
  · rename_i h2
    have hn := stop_not hax hdi ok.hh (by assumption) (by assumption)
    have hz := before ok.z hno hn
    have h15 : i % 16 ≠ 15 := fun h => (beq_eq_false_iff_ne.mp h2) (BitVec.eq_of_toNat_eq (by rw [low7, hnx]; show _ = 0; lia))
    have e1 : (i + 1) / 16 = i / 16 := by lia
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.look (i + 1)) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact at_look hc (by lia) (by rw [e1]; exact hdx) (by rw [e1]; exact h10) (by rw [far_next hi h15]; exact hnx) (upto hno hn)
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 3 * (Z - (i + 1)) + 2 < 3 * (Z - i) + 2; lia
  · rename_i h2 h3
    have hn := stop_not hax hdi ok.hh (by assumption) (by assumption)
    have hz := before ok.z hno hn
    have h15 : i % 16 = 15 := by have := congrArg BitVec.toNat h2; rw [low7, hnx, show (0#8).toNat = 0 from rfl] at this; lia
    have h63 : i / 16 ≠ 63 := fun h => (beq_eq_false_iff_ne.mp h3) (by rw [h10, h]; rfl)
    have e1 : 16 * (i / 16 + 1) = i + 1 := by lia
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.place (i / 16 + 1)) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact at_place hc (by lia) hdx ((count_next h10 (by lia) (by lia)).trans (by rw [Nat.sub_sub])) (by rw [e1]; exact upto hno hn)
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 3 * (Z - 16 * (i / 16 + 1)) + 3 < 3 * (Z - i) + 2; lia
  · rename_i h2 h3
    have hn := stop_not hax hdi ok.hh (by assumption) (by assumption)
    have hz := before ok.z hno hn
    have h15 : i % 16 = 15 := by have := congrArg BitVec.toNat h2; rw [low7, hnx, show (0#8).toNat = 0 from rfl] at this; lia
    have h63 : i / 16 = 63 := by
      have := congrArg BitVec.toNat h3
      rw [h10, show (1#32).toNat = 1 from rfl, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      lia
    have e1 : i + 1 = 1024 := by lia
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.on 1024) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre =>
      refine at_on hc (Nat.le_refl _) ?_ (by rw [← e1]; exact upto hno hn)
      rw [ring_word hnx (by rw [h9]; exact ok.mask), far_ring0, far_last (by lia)]
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 3 * (Z - 1024) + 2 < 3 * (Z - i) + 2; lia

theorem r_on {post : MachineState → Prop} (i : Nat) : (cuts Z x R ra t).Region post (.on i) := by
  xenter hk
  obtain ⟨hc, hi, hax, hno⟩ := hpre
  have h8 : s.regs.r8 = t.regs.r8 := hc.2.2.2.2.2.2.1
  have h9 : s.regs.r9 = t.regs.r9 := hc.2.2.2.2.2.2.2.1
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hc.2.2.2.2.2.1]; exact ok.hdi
  have hacc := ok.acc
  unfold FMem
  have hlt := far_lt ok.m4 x.h i
  have hl : (s.regs.rax.toBitVec &&& s.regs.r9.toBitVec).toNat / 8 < x.ws.length := by rw [hax, ok.len]; lia
  have h8m : (s.regs.rax.toBitVec &&& s.regs.r9.toBitVec).toNat % 8 = 0 := by lia
  have hnx := next_word hax ok.m4 ok.m31
  rw [← h8] at hacc ⊢
  xrun hk
  · rename_i _ h0
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.ret i) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact at_ret hc hax (stop_zero hax h0) hno
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 0 < 3 * (Z - i) + 2; lia
  · rename_i _ _ h1
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.ret i) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact at_ret hc hax (stop_key hax hdi ok.hh h1) hno
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 0 < 3 * (Z - i) + 2; lia
  · have hn := stop_not hax hdi ok.hh (by assumption) (by assumption)
    have hz := before ok.z hno hn
    refine X86WP.Loop.exit_cut (C := cuts Z x R ra t) (.on (i + 1)) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact at_on hc (by lia) (by rw [ring_word hnx (by rw [h9]; exact ok.mask), far_ring hi]) (upto hno hn)
    case mem => show SepProp.Satisfies (FMem x R ra t) m; unfold FMem; rw [← h8]; exact hm
    case meas => show 3 * (Z - (i + 1)) + 2 < 3 * (Z - i) + 2; lia

theorem r_ret (i : Nat) : (cuts Z x R ra t).Region (krFarC.Outcome 24 x R ra t) (.ret i) := by
  xenter hk
  obtain ⟨⟨hsp, hsv, hdf, hkp, hsi, hdi, h8, h9, h11⟩, hax, hst, hno⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  obtain ⟨hsr, hsw⟩ := ok.stk
  have e1 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [← hsp] at hsr
  unfold FMem
  rw [← hsp, e1, e2, e3]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨by show s.regs.rsp.toBitVec + 32#64 = _; rw [e3]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkp, trivial⟩
  apply sysv_ret_mem (by lia)
  show SepProp.Satisfies (_ ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 24 ∗ krFarC.post x t.noMem _ ∗ R) m
  have e24 : memRegion (t.regs.rsp.toBitVec - 24#64) 24 = memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec + 16#64) 8 := by
    rw [← hsp, show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    rw [show s.regs.rsp.toBitVec + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [e24, e3]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_) hm
  refine entails_trans ?_ (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (SepProp.pure_intro (P := t.regs.r8.toBitVec ↦₆₄* x.ws)
    ⟨⟨i, hst, hno, hax⟩, rfl, rfl, hsi, hdi, h8, h9, rfl, h11⟩)))
  refine entails_trans (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

end

/-- **`kr_far` meets its contract**, with the 24 bytes of its three pushes. -/
theorem krFar_meets_code {k : Nat} (hk : XInfixAt code k) : krFarC.Meets 24 (Kraken.Labels.label! "kr_far") := by
  intro x R ra t hcall ⟨hdi, hh, m4, m31, len, mask, p, hp, h0⟩ hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨-, hdf, -⟩ := hcall
  obtain ⟨Z, hZ⟩ := far_meets x.m x.h hp
  have ok : Ok x t Z := ⟨hdi, hh, m4, m31, len, mask, .inl (by rw [hZ]; exact h0), hacc, hstk, hdf⟩
  exact (cuts Z x R ra t).runs_label (post := krFarC.Outcome 24 x R ra t)
    (fun | .entry => r_entry hk ok | .place i => r_place hk ok i | .look i => r_look hk ok i | .on i => r_on hk ok i | .ret i => r_ret hk ok i)
    .entry rfl rfl hmem

/-- **`kr_far` meets its contract** on every host that holds this text of it, at every placement. -/
theorem kr_far_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_far k) : krFarC.Meets 24 (Kraken.Labels.label! "kr_far") :=
  krFar_meets_code (by rw [← code_eq_text] at hk; exact hk.append_left.append_left.append_left)

end ConLecheX86.F2.Prove.Kept.KrFar
