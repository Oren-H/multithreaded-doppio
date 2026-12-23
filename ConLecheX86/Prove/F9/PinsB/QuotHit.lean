import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F9.PinsB.QuotLink
import ConLecheX86.Prove.F9.LpsNodup

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Model.Builtin (cBIH rdS)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.F1.Decl (quotCode u32At lpsWords LpsAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinsB.QuotHit

/-! ## The code of `quot_pin_hit.s`: `quot_hit_at`, `quot_lifted`, `quot_pin_hit` -/

def h0 : Program := ⸨prog|
quot_hit_at:
  cmpl 4(%rdi), %esi
  jne quot_hit_at__no0
  movl (%rdx), %eax
  cmpl 12(%rdi), %eax
  jne quot_hit_at__no0
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rdx, %rbp
  movq %rcx, %r12
  movq %rax, %r13
  leaq 4(%rdx), %rdi
  movq %rax, %rsi
  callq lps_nodup
  testl %eax, %eax
  je quot_hit_at__no
  movq %r13, (%rsp)
  leaq 16(%rbx), %rax
  movq %rax, 8(%rsp)
  leaq 4(%rbp), %rax
  movq %rax, 16(%rsp)
  movq %r12, %rdi
  movl 8(%rbx), %esi
  movq %rsp, %rdx
  callq pin_eqe
  jmp quot_hit_at__out⸩

def h1 : Program := ⸨prog|
quot_hit_at__no:
  xorl %eax, %eax⸩

def h2 : Program := ⸨prog|
quot_hit_at__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def h3 : Program := ⸨prog|
quot_hit_at__no0:
  xorl %eax, %eax
  retq⸩

def l0 : Program := ⸨prog|
quot_lifted:
  cmpq $4, %rdi
  ja cl_exhausted
  testq %rdi, %rdi
  je quot_lifted__type
  cmpq $4, %rdi
  je quot_lifted__sound
  xorl %eax, %eax
  retq⸩

def l1 : Program := ⸨prog|
quot_lifted__type:
  leaq 10752(%r14), %rdi
  jmp quot_hit_at⸩

def l2 : Program := ⸨prog|
quot_lifted__sound:
  leaq 10880(%r14), %rdi
  jmp quot_hit_at⸩

def p0 : Program := ⸨prog|
quot_pin_hit:
  cmpq $4, %rdi
  ja cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, %r13
  callq quot_lifted
  testl %eax, %eax
  jne quot_pin_hit__yes
  imulq $128, %rbx, %rax
  leaq 10112(%r14,%rax), %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  movq %r13, %rcx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp quot_hit_at⸩

def p1 : Program := ⸨prog|
quot_pin_hit__yes:
  movl $1, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := h0 ++ h1 ++ h2 ++ h3 ++ l0 ++ l1 ++ l2 ++ p0 ++ p1

theorem code_eq_text : code = ConLecheX86.Text.F9A2.fn.quot_pin_hit := by rfl

variable [XHost]

/-! ## Lists split at a cell -/

omit [XHost] in
theorem w32_split (a : BitVec 64) (hs : List (BitVec 32)) (b : Nat) (hb : b ≤ hs.length) :
    X86WP.Heap.pointsToWords32 a hs = X86WP.Heap.pointsToWords32 a (hs.take b) ∗
      X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * b)) (hs.drop b) := by
  conv => lhs; rw [← List.take_append_drop b hs]
  rw [WordList.words32_append, List.length_take, Nat.min_eq_left hb]

omit [XHost] in
theorem w64_split (a : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (ho : o ≤ ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take o) ∗ ((a + BitVec.ofNat 64 (8 * o)) ↦₆₄* ws.drop o) := by
  conv => lhs; rw [← List.take_append_drop o ws]
  rw [WordList.words_append, List.length_take, Nat.min_eq_left ho]

omit [XHost] in
theorem getD_drop32 (hs : List (BitVec 32)) (b j : Nat) : (hs.drop b).getD j 0#32 = hs.getD (b + j) 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [XHost] in
theorem getD_drop64 (ws : List (BitVec 64)) (o j : Nat) : (ws.drop o).getD j 0#64 = ws.getD (o + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [XHost] in
/-- The four first cells of a list of 32-bit cells, one by one. -/
theorem drop4 (P : BitVec 64) (hs : List (BitVec 32)) (b : Nat) (h : b + 4 ≤ hs.length) :
    X86WP.Heap.pointsToWords32 P (hs.drop b) = (P ↦₃₂ hs.getD b 0#32) ∗ ((P + 4#64) ↦₃₂ hs.getD (b + 1) 0#32) ∗
      ((P + 8#64) ↦₃₂ hs.getD (b + 2) 0#32) ∗ ((P + 12#64) ↦₃₂ hs.getD (b + 3) 0#32) ∗
      X86WP.Heap.pointsToWords32 (P + 16#64) (hs.drop (b + 4)) := by
  rw [List.drop_eq_getElem_cons (by omega : b < hs.length),
    List.drop_eq_getElem_cons (by omega : b + 1 < hs.length),
    List.drop_eq_getElem_cons (by omega : b + 1 + 1 < hs.length),
    List.drop_eq_getElem_cons (by omega : b + 1 + 1 + 1 < hs.length)]
  simp only [X86WP.Heap.pointsToWords32_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : b < hs.length), List.getElem?_eq_getElem (by omega : b + 1 < hs.length),
    List.getElem?_eq_getElem (by omega : b + 2 < hs.length), List.getElem?_eq_getElem (by omega : b + 3 < hs.length),
    Option.getD_some]
  have a1 : P + 4#64 + 4#64 = P + 8#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : P + 8#64 + 4#64 = P + 12#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : P + 12#64 + 4#64 = P + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1, a2, a3]

omit [XHost] in
/-- The first word of a list of 64-bit words. -/
theorem drop1 (Q : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (h : o < ws.length) :
    (Q ↦₆₄* ws.drop o) = (Q ↦₆₄ ws.getD o 0#64) ∗ ((Q + 8#64) ↦₆₄* ws.drop (o + 1)) := by
  rw [List.drop_eq_getElem_cons h, pointsToWords64_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
theorem mr_split8 (a : BitVec 64) (n : Nat) (hn : 8 + n ≤ 2 ^ 64) :
    memRegion a (8 + n) = memRegion a 8 ∗ memRegion (a + 8#64) n :=
  memRegion_split a 8 n hn

omit [XHost] in
/-- The 64 bytes below `r` as eight cells. -/
theorem region64 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 64) 64 = memRegion (r - 64#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
      (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8)))))) := by
  show memRegion (r - 64#64) (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) = _
  rw [mr_split8 _ _ (by decide), mr_split8 _ _ (by decide), mr_split8 _ _ (by decide), mr_split8 _ _ (by decide),
    mr_split8 _ _ (by decide), mr_split8 _ _ (by decide), mr_split8 _ _ (by decide)]
  have e2 : r - 64#64 + 8#64 = r - 56#64 := by bv_omega
  have e3 : r - 56#64 + 8#64 = r - 48#64 := by bv_omega
  have e4 : r - 48#64 + 8#64 = r - 40#64 := by bv_omega
  have e5 : r - 40#64 + 8#64 = r - 32#64 := by bv_omega
  have e6 : r - 32#64 + 8#64 = r - 24#64 := by bv_omega
  have e7 : r - 24#64 + 8#64 = r - 16#64 := by bv_omega
  have e8 : r - 16#64 + 8#64 = r - 8#64 := by bv_omega
  rw [e2, e3, e4, e5, e6, e7, e8]

omit [XHost] in
theorem rec_bound {b : Nat} {ci : ConstantInfo} (h : recG gH b = some ci) :
    b + 4 + ci.toConstantVal.levelParams.length ≤ cBIH := by
  obtain ⟨-, -, hc, hl⟩ := recG_cv h
  have lt_of {i : Nat} {v : BV} (hv : rdS gH i = some v) : i < cBIH := by
    rw [rdS_eq] at hv
    by_cases hi : i < cBIH
    · exact hi
    · simp [hi] at hv
  have h3 : b + 3 < cBIH := by
    rw [gR_eq] at hc
    exact lt_of (rOf_some hc)
  rcases hp : ci.toConstantVal.levelParams.length with _ | p
  · omega
  · have hx : ci.toConstantVal.levelParams[p]? = some (ci.toConstantVal.levelParams[p]'(by omega)) :=
      List.getElem?_eq_getElem _
    have := hl p _ hx
    rw [gN_eq] at this
    have := lt_of (nOf_some this)
    omega

/-! ## The contract of `quot_hit_at` -/

structure QA where
  L : LList
  cv : CValH
  b : Nat
  pin : ConstantInfo

/-- The signature: `rdi` = the pinned record (`S + 8192 + 4 b`), `rsi` = the name, `rdx` = the list, `rcx` = the
type; 64 bytes of stack (four pushes, the 24-byte map block, a return cell). -/
def hitSig : PSig QA where
  regs x a t := t.regs.rdi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * a.b) ∧
    t.regs.rsi.toBitVec.toNat = a.cv.name ∧ t.regs.rdx.toBitVec = a.L.addr ∧
    t.regs.rcx.toBitVec.toNat = a.cv.type ∧ CvA.ok x.st ⟨a.L, a.cv⟩ ∧ recG gH a.b = some a.pin
  xcells a := a.L.cells
  xacc a := a.L.acc
  need := 64

/-- **The contract of `quot_hit_at`**: `rax` = `quotPinHitAtH st pin cv` (1 or 0). -/
def hitC : Contract (CArgs QA) := pC hitSig (fun x a => quotPinHitAtH x.st a.pin a.cv)

inductive Cut | entry

omit [XHost] in
/-- The frame of four pushes and a 24-byte block (cells or bytes), given back to the stack area. -/
theorem fc_close (lo r : BitVec 64) (h : lo.toNat + 64 ≤ r.toNat) (A1 A2 A3 : SepProp)
    (h1 : A1 ⊢ memRegion (r - 40#64) 8) (h2 : A2 ⊢ memRegion (r - 48#64) 8) (h3 : A3 ⊢ memRegion (r - 56#64) 8)
    (v1 v2 v3 v4 : BitVec 64) :
    ((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v1) ∗ A1 ∗ A2 ∗ A3 ∗
      memRegion (r - 64#64) 8 ∗ memRegion lo ((r - 64#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 64 h, region64]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono h1
    (sepConj_mono h2 (sepConj_mono_left h3))))))) ?_
  xent

omit [XHost] in
/-- The count word: the low half of word `o` is the list's length. -/
theorem cnt_val {lw : List (BitVec 64)} {o n : Nat} (h : ConLecheX86.Prove.F1.Decl.u32At lw o 0 = n) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (lw.getD o 0#64)) = BitVec.ofNat 64 n := by
  have e : ConLecheX86.Prove.F1.Decl.u32At lw o 0 = (lw.getD (o + 0 / 2) 0#64).toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 := rfl
  rw [← h, e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero,
    Nat.pow_zero, Nat.div_one]

omit [XHost] in
theorem cnt32 {lw : List (BitVec 64)} {o n : Nat} (h : ConLecheX86.Prove.F1.Decl.u32At lw o 0 = n) :
    (BitVec.setWidth 32 (lw.getD o 0#64)).toNat = n := by
  have e : ConLecheX86.Prove.F1.Decl.u32At lw o 0 = (lw.getD (o + 0 / 2) 0#64).toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 := rfl
  rw [← h, e, BitVec.toNat_setWidth]
  simp

omit [XHost] in
/-- A 32-bit compare of a zero-extended handle with a cell. -/
theorem cmp32 {r : BitVec 64} {c : BitVec 32} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 32 r = c) ↔ n = c.toNat := by
  constructor
  · intro h; rw [← h, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn, h]

omit [XHost] in
theorem mapM_of_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} (hl : l.length = r.length),
      (∀ i (h : i < l.length), f l[i] = some (r[i]'(by rw [← hl]; exact h))) → l.mapM f = some r
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: r, hl, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := mapM_of_getElem (f := f) (l := l) (r := r) (by simpa using hl)
      (fun i hi => by have := h (i + 1) (by simp; omega); simpa using this)
    simp [List.mapM_cons, h0, ih]

/-- The pin's level-parameter handles, as `pin_eqe`'s map block reads them (`k` slots from `b + 4`). -/
def lpH (hs : List (BitVec 32)) (b k : Nat) : List Handle :=
  (List.range k).map fun j => (hs.getD (b + 4 + j) 0#32).toNat

omit [XHost] in
theorem lpH_length (hs : List (BitVec 32)) (b k : Nat) : (lpH hs b k).length = k := by simp [lpH]

omit [XHost] in
theorem lpH_get (hs : List (BitVec 32)) (b k j : Nat) (hj : j < (lpH hs b k).length) :
    (lpH hs b k)[j] = (hs.getD (b + 4 + j) 0#32).toNat := by simp [lpH]

omit [XHost] in
theorem lpH_names {st : Store} {hs : List (BitVec 32)} {b : Nat} {cv : ConstantVal} (hp : PinRecAt st hs b cv) :
    (lpH hs b cv.levelParams.length).mapM st.decodeN = some cv.levelParams := by
  refine mapM_of_getElem (by rw [lpH_length]) fun i hi => ?_
  rw [lpH_get]
  exact hp.2.2.2 i _ (List.getElem?_eq_getElem _)

end ConLecheX86.Prove.F9.PinsB.QuotHit
