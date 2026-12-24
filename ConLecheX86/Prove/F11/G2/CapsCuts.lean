import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Caps

open ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf

def b0 : Program := ⸨prog|
ib_caps_at:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %r12d
  movq %rcx, %r13
  movq $4, 0(%r13)
  movl 12(%rbx), %eax
  movq %rax, 24(%r13)
  movl 0(%rbx), %eax
  cmpq %rax, %rbp
  jae ib_caps_at__all
  imulq $40, %rbp, %rcx
  addq 48(%rbx), %rcx
  movl 12(%rcx), %eax
  shlq $32, %rax
  movl 12(%rbx), %edx
  orq %rdx, %rax
  movq %rax, 24(%r13)
  movl 8(%rcx), %edi
  callq ib_former_shape
  testl %edx, %edx
  jne ib_caps_at__all
  movq 0(%r13), %rax
  orq $131072, %rax
  movq %rax, 0(%r13)⸩

def b1 : Program := ⸨prog|
ib_caps_at__all:
  movl 0(%rbx), %edi
  addq $2, %rdi
  shrq %rdi
  shlq $3, %rdi
  callq ib_alloc
  movl 0(%rbx), %ecx
  leaq 2(%rcx), %rdx
  shrq %rdx
  shlq $3, %rdx
  movq $0, -8(%rax,%rdx)
  movl %ecx, (%rax)
  movq 48(%rbx), %rsi
  xorl %edx, %edx
  testq %rcx, %rcx
  je ib_caps_at__alld⸩

def b2 : Program := ⸨prog|
ib_caps_at__allp:
  movl 0(%rsi), %edi
  movl %edi, 4(%rax,%rdx,4)
  addq $40, %rsi
  incq %rdx
  cmpq %rcx, %rdx
  jne ib_caps_at__allp⸩

def b3 : Program := ⸨prog|
ib_caps_at__alld:
  movq %rax, 32(%r13)
  xorl %edi, %edi
  movl 0(%rbx), %eax
  cmpq %rax, %rbp
  jae ib_caps_at__csz
  imulq $40, %rbp, %rcx
  addq 48(%rbx), %rcx
  movl 20(%rcx), %edi⸩

def b4 : Program := ⸨prog|
ib_caps_at__csz:
  movq %rdi, (%rsp)
  addq $2, %rdi
  shrq %rdi
  shlq $3, %rdi
  callq ib_alloc
  movq (%rsp), %rcx
  leaq 2(%rcx), %rdx
  shrq %rdx
  shlq $3, %rdx
  movq $0, -8(%rax,%rdx)
  movl %ecx, (%rax)
  testq %rcx, %rcx
  je ib_caps_at__ctd
  imulq $40, %rbp, %rsi
  addq 48(%rbx), %rsi
  movl 16(%rsi), %esi
  imulq $24, %rsi, %rsi
  addq 56(%rbx), %rsi
  xorl %edx, %edx⸩

def b5 : Program := ⸨prog|
ib_caps_at__ctp:
  movl 0(%rsi), %edi
  movl %edi, 4(%rax,%rdx,4)
  addq $24, %rsi
  incq %rdx
  cmpq %rcx, %rdx
  jne ib_caps_at__ctp⸩

def b6 : Program := ⸨prog|
ib_caps_at__ctd:
  movq %rax, 40(%r13)
  movq $0, 48(%r13)
  movq $0, 56(%r13)
  cmpq $1, (%rsp)
  jne ib_caps_at__done
  testl %r12d, %r12d
  jne ib_caps_at__done
  imulq $40, %rbp, %rcx
  addq 48(%rbx), %rcx
  cmpl $0, 12(%rcx)
  jne ib_caps_at__done
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq ib_flags_at
  testl $4096, %eax
  je ib_caps_at__done
  movq 0(%r13), %rax
  orq $65536, %rax
  movq %rax, 0(%r13)⸩

def b7 : Program := ⸨prog|
ib_caps_at__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-! ## The model -/

/-- **The capability record the text writes**, field by field (`blockCapsAt`'s three arms). -/
def capsV (p : BlockShape) (i : Nat) (isRec nz : Bool) : IndCapsH :=
  if h : i < p.members.length then
    { eta := if (p.members[i]).ctors.length = 1 ∧ (p.members[i]).nIdx = 0 ∧ isRec = false then
          (p.flagsAt i).hasEta else false
      all := p.memberNames, nparams := p.nP, nIdx := (p.members[i]).nIdx,
      ctors := (p.members[i]).ctors.map (·.1.name), neverZero := nz }
  else { all := p.memberNames, nparams := p.nP, nIdx := 0, ctors := [], neverZero := nz }

theorem caps_lt (I : IndCtx RState) (p : BlockShape) (i : Nat) (isRec : Bool) (hi : i < p.members.length)
    {σ σ1 : RState} {z : ConLeche.PropWhen} (hz : @formerZ RState I (p.members[i]).declared σ = .ok (z, σ1)) :
    @blockCapsAt RState I p i isRec σ = .ok (capsV p i isRec z.isNever, σ1) := by
  have hg : p.members[i]? = some p.members[i] := List.getElem?_eq_getElem hi
  unfold blockCapsAt memberNeverZero
  simp only [hg, bind, StateT.bind, Pure.pure, StateT.pure, hz, Except.bind]
  unfold capsV
  rw [dite_eq_left hi]
  generalize hc : (p.members[i]).ctors = cs
  match cs with
  | [] => rfl
  | [c] =>
    simp only [List.length_singleton, List.map_cons, List.map_nil, true_and]
    by_cases h0 : (p.members[i]).nIdx = 0 <;> cases isRec <;> simp [h0] <;> rfl
  | c :: d :: cs => rfl

theorem caps_ge (I : IndCtx RState) (p : BlockShape) (i : Nat) (isRec : Bool) (hi : ¬ i < p.members.length)
    (σ : RState) : @blockCapsAt RState I p i isRec σ = .ok (capsV p i isRec false, σ) := by
  have hg : p.members[i]? = none := List.getElem?_eq_none (by lia)
  unfold blockCapsAt memberNeverZero
  simp only [hg, bind, StateT.bind, Pure.pure, StateT.pure, Except.bind]
  unfold capsV
  rw [dite_eq_right hi]
  rfl

/-! ## Words of the room -/

theorem cells_words (a : BitVec 64) (k : Nat) :
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  induction k generalizing a with
  | zero =>
    rw [cells_zero]
    exact entails_trans (pure_intro (P := emp) (show ([] : List (BitVec 64)).length = 0 from rfl))
      (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = 0⌝ ∗ (a ↦₆₄* ws)) [])
  | succ k ih =>
    rw [cells_succ]
    refine sepExists_elim fun v => ?_
    refine entails_trans (sepConj_mono_right (ih _)) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_
      (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = k + 1⌝ ∗ (a ↦₆₄* ws)) (v :: ws))
    refine entails_trans ?_ (pure_intro (by simp [hl]))
    rw [pointsToWords64_cons]; exact entails_refl _

theorem region_words (a : BitVec 64) (m : Nat) (h : 8 * m ≤ 2 ^ 64) :
    memRegion a (8 * m) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = m⌝ ∗ (a ↦₆₄* ws) := by
  rw [memRegion_cells a m h]; exact cells_words a m

/-- The descriptor's 40 bytes from word 3, word by word. -/
theorem split40 (a : BitVec 64) :
    memRegion (a + 24#64) 40 = (memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8 ∗
      memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 8) := by
  rw [show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : a + 32#64 + BitVec.ofNat 64 8 = a + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : a + 40#64 + BitVec.ofNat 64 8 = a + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : a + 48#64 + BitVec.ofNat 64 8 = a + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4]

/-- The five words from word 3 of the descriptor, as `capsOut` has them. -/
theorem words5 (a w3 w4 w5 w6 w7 : BitVec 64) :
    ((a + 24#64) ↦₆₄* [w3, w4, w5, w6, w7]) = (((a + 24#64) ↦₆₄ w3) ∗ ((a + 32#64) ↦₆₄ w4) ∗
      ((a + 40#64) ↦₆₄ w5) ∗ ((a + 48#64) ↦₆₄ w6) ∗ ((a + 56#64) ↦₆₄ w7)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have e1 : a + 24#64 + 8#64 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : a + 32#64 + 8#64 = a + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : a + 40#64 + 8#64 = a + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : a + 48#64 + 8#64 = a + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4]

theorem lo_putW0 (x : BitVec 64) (g : BitVec 32) : (putW x 0 .W32 g).setWidth 32 = g := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_putW x 0 .W32 g (by decide)]
  simp only [Width.bytes, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]
  have := g.isLt
  show (g.toNat + x.toNat / 2 ^ 32 * 2 ^ 32) % 2 ^ 32 = g.toNat
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by simpa using g.isLt)

theorem hi_putW0 (x : BitVec 64) (g : BitVec 32) :
    ((putW x 0 .W32 g) >>> 32).setWidth 32 = (x >>> 32).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    toNat_putW x 0 .W32 g (by decide)]
  simp only [Width.bytes, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add,
    Nat.shiftRight_eq_div_pow]
  have hg := g.isLt
  have e : (g.toNat + x.toNat / 2 ^ 32 * 2 ^ 32) / 2 ^ 32 = x.toNat / 2 ^ 32 := by
    rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by simpa using hg), Nat.zero_add]
  rw [e]

theorem lo_putW4 (x : BitVec 64) (r : BitVec 32) : (putW x 4 .W32 r).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_putW x 4 .W32 r (by decide)]
  simp only [Width.bytes]
  have hx := x.isLt
  have e1 : x.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hx
  show (x.toNat % 2 ^ 32 + r.toNat * 2 ^ 32 + x.toNat / 2 ^ 64 * 2 ^ 64) % 2 ^ 32 = x.toNat % 2 ^ 32
  rw [e1, Nat.zero_mul, Nat.add_zero, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem hi_putW4 (x : BitVec 64) (r : BitVec 32) : ((putW x 4 .W32 r) >>> 32).setWidth 32 = r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, toNat_putW x 4 .W32 r (by decide)]
  simp only [Width.bytes, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hr := r.isLt
  have e1 : x.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hx
  show (x.toNat % 2 ^ 32 + r.toNat * 2 ^ 32 + x.toNat / 2 ^ 64 * 2 ^ 64) / 2 ^ 32 % 2 ^ 32 = r.toNat
  rw [e1, Nat.zero_mul, Nat.add_zero, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
  exact Nat.mod_eq_of_lt hr

/-- The word list after a 32-bit store at u32 index `i` (byte `4 i`). -/
def put32 (ws : List (BitVec 64)) (i : Nat) (v : BitVec 32) : List (BitVec 64) :=
  ws.set (4 * i / 8) (putW (ws.getD (4 * i / 8) 0#64) (4 * i % 8) .W32 v)

theorem length_put32 (ws : List (BitVec 64)) (i : Nat) (v : BitVec 32) : (put32 ws i v).length = ws.length := by
  simp [put32]

theorem getD_set' (l : List (BitVec 64)) (j k : Nat) (v : BitVec 64) :
    (l.set j v).getD k 0#64 = if j = k ∧ j < l.length then v else l.getD k 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = k
  · subst h
    by_cases hl : j < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

/-- **The u32 cells after a store at u32 index `i`**: `v` at `i`, the others unchanged. -/
theorem u32At_put32 (ws : List (BitVec 64)) (i : Nat) (v : BitVec 32) (hi : i / 2 < ws.length) (l : Nat) :
    u32At (put32 ws i v) l = if l = i then v else u32At ws l := by
  have e1 : 4 * i / 8 = i / 2 := by lia
  unfold put32 u32At lo32 hi32
  rw [e1]
  rcases Nat.mod_two_eq_zero_or_one i with hp | hp <;> rcases Nat.mod_two_eq_zero_or_one l with hq | hq
  · have e2 : 4 * i % 8 = 0 := by lia
    rw [e2]
    simp only [hq, ↓reduceIte, getD_set', hi, and_true]
    by_cases hli : l = i
    · subst hli; simp [lo_putW0]
    · have : ¬ i / 2 = l / 2 := by lia
      simp [this, hli]
  · have e2 : 4 * i % 8 = 0 := by lia
    rw [e2]
    simp only [hq, getD_set', hi, and_true]
    have hli : l ≠ i := by lia
    by_cases hd : i / 2 = l / 2
    · simp [hd, hli, hi_putW0]
    · simp [hd, hli]
  · have e2 : 4 * i % 8 = 4 := by lia
    rw [e2]
    simp only [hq, getD_set', hi, and_true]
    have hli : l ≠ i := by lia
    by_cases hd : i / 2 = l / 2
    · simp [hd, hli, lo_putW4]
    · simp [hd, hli]
  · have e2 : 4 * i % 8 = 4 := by lia
    rw [e2]
    simp only [hq, getD_set', hi, and_true]
    by_cases hli : l = i
    · subst hli; simp [hi_putW4]
    · have : ¬ i / 2 = l / 2 := by lia
      simp [this, hli]

/-! ## Reading the chunks -/

theorem ro_acc [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub _ _ (by lia)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

/-! ## The cuts -/

section Cuts

variable [XHost] (T : TierI)

/-- The measures' unit: above every loop count. -/
abbrev MB : Nat := 2 ^ 34

end Cuts

end ConLecheX86.Prove.F11.G2.Caps
