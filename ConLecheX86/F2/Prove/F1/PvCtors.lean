import ConLecheX86.Prove.F1.PvCtors
import ConLecheX86.F2.Prove.F1.PvTele

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvCtors

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pv_ctors:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %r13
  movq %rsi, (%rsp)
  movq 16(%r13), %rbx
  movq 24(%r13), %rax
  movq %rax, 16(%rsp)
  movq 824(%r14), %rbp⸩

def b1 : Program := ⸨prog|
pv_ctors__type:
  cmpq $0, 16(%rsp)
  jz pv_ctors__ret
  lea 24(%rbx), %rax
  movq 8(%rax), %rax
  movq %rax, 8(%rsp)
  xorl %r12d, %r12d⸩

def b2 : Program := ⸨prog|
pv_ctors__ctor:
  cmpq 8(%rsp), %r12
  jae pv_ctors__next
  movq (%rbp), %rax
  movq 32(%r13), %rsi
  movq 40(%r13), %rdi
  xorl %r8d, %r8d⸩

def b3 : Program := ⸨prog|
pv_ctors__find:
  testq %rdi, %rdi
  jz pv_ctors__found
  cmpq 48(%rsi), %rax
  jnz pv_ctors__skip
  movq %rsi, %r8⸩

def b4 : Program := ⸨prog|
pv_ctors__skip:
  addq $80, %rsi
  subq $1, %rdi
  jmp pv_ctors__find⸩

def b5 : Program := ⸨prog|
pv_ctors__found:
  testq %r8, %r8
  jz cl_reject
  movq %r8, (%rbp)
  movq (%r8), %rax
  testl $1, %eax
  jz pv_ctors__nocidx
  cmpq 8(%r8), %r12
  jnz cl_reject⸩

def b6 : Program := ⸨prog|
pv_ctors__nocidx:
  testl $2, %eax
  jz pv_ctors__noinduct
  movq 80(%rbx), %rcx
  cmpq 16(%r8), %rcx
  jnz cl_reject⸩

def b7 : Program := ⸨prog|
pv_ctors__noinduct:
  movq 72(%r8), %rdi
  call pv_tele
  subq (%rsp), %rax
  jb cl_reject
  movq (%rbp), %r8
  cmpq 56(%r8), %rax
  jnz cl_reject
  addq $16, %rbp
  addq $1, %r12
  jmp pv_ctors__ctor⸩

def b8 : Program := ⸨prog|
pv_ctors__next:
  addq $160, %rbx
  subq $1, 16(%rsp)
  jmp pv_ctors__type⸩

def b9 : Program := ⸨prog|
pv_ctors__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  ret⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

/-- The ghost values of a call: LREC (address, words), the state block `S`, ORD (base, words), INDBUF (base, words)
with the TYPE blocks at word offset `o` (`n`) and the CTOR blocks at word offset `oc` (`c`), the arena (base `B`,
words `AW`) and its store, and the declared parameter count `nPd`. -/
structure Args where
  lr : BitVec 64
  LR : List (BitVec 64)
  S : BitVec 64
  ob : BitVec 64
  OW : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  n : Nat
  oc : Nat
  c : Nat
  B : BitVec 64
  us : List (BitVec 32)
  st : Store
  nPd : Nat

/-- The number of constructors type `i` lists (word 4 of a TYPE block). -/
def cnt (x : Args) (i : Nat) : Nat := wn x.IW (x.o + 20 * i + 4)

/-- The ORD index of type `i`'s first listed constructor. -/
def pre (x : Args) (i : Nat) : Nat := ((List.range i).map (cnt x)).sum

def lastName (x : Args) (w : BitVec 64) : Option Nat :=
  (List.range x.c).foldl (fun acc y => if x.IW.getD (x.oc + 10 * y + 6) 0#64 = w then some y else acc) none

/-- The address of constructor block `y`. -/
def ctorAddr (x : Args) (y : Nat) : BitVec 64 := x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y))

def ctorsOut (x : Args) : List (BitVec 64) :=
  x.OW.mapIdx fun j w =>
    if j % 2 = 0 ∧ j / 2 < x.c then (match lastName x w with | some y => ctorAddr x y | none => w) else w

/-- Entry `pre i + j` (type `i`'s `j`-th listed name) passes validateIndH's checks of one listed constructor. -/
def CtorOK (x : Args) (i j : Nat) : Prop :=
  ∃ y, lastName x (x.OW.getD (2 * (pre x i + j)) 0#64) = some y ∧
    ((wn x.IW (x.oc + 10 * y)).testBit 0 = true → wn x.IW (x.oc + 10 * y + 1) = j) ∧
    ((wn x.IW (x.oc + 10 * y)).testBit 1 = true →
      x.IW.getD (x.oc + 10 * y + 2) 0#64 = x.IW.getD (x.o + 20 * i + 10) 0#64) ∧
    ∃ len, piTeleLenH x.st (wn x.IW (x.oc + 10 * y + 9)) 0 = .ok len ∧ x.nPd + wn x.IW (x.oc + 10 * y + 7) = len

/-- What the caller gives: `rdi` LREC (words 2..5: the TYPE blocks, `n`, the CTOR blocks, `c`), `rsi` = `nPd`,
`r14` the state block, `r15` the arena; INDBUF inside the address space and not at address 0 (a block address is
never 0, the code's "not found"); the types' counts sum to `c` (`pv_flat`'s result); each constructor's type word a
handle of an expression node of a well-formed store whose arena words stand for it. -/
def ArgsOK (x : Args) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.lr ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.nPd ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.n ∧ x.LR.getD 4 0#64 = x.ib + BitVec.ofNat 64 (8 * x.oc) ∧
  x.LR.getD 5 0#64 = BitVec.ofNat 64 x.c ∧
  x.o + 20 * x.n ≤ x.IW.length ∧ x.oc + 10 * x.c ≤ x.IW.length ∧
  0 < x.ib.toNat ∧ x.ib.toNat + 8 * x.IW.length < 2 ^ 64 ∧
  2 * x.c ≤ x.OW.length ∧ x.ob.toNat + 8 * x.OW.length < 2 ^ 64 ∧
  pre x x.n = x.c ∧ x.nPd < 2 ^ 64 ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧
  ∀ y, y < x.c → wn x.IW (x.oc + 10 * y + 9) < 2 ^ 32 ∧ (x.st.viewE? (wn x.IW (x.oc + 10 * y + 9))).isSome

/-- The memory of a call, with ORD's words `W`. -/
def Cells (x : Args) (W : List (BitVec 64)) : SepProp :=
  (x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ (x.ob ↦₆₄* W) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us)

/-- What `ArgsOK` says besides the four argument registers. -/
def Static (x : Args) : Prop :=
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.n ∧ x.LR.getD 4 0#64 = x.ib + BitVec.ofNat 64 (8 * x.oc) ∧
  x.LR.getD 5 0#64 = BitVec.ofNat 64 x.c ∧
  x.o + 20 * x.n ≤ x.IW.length ∧ x.oc + 10 * x.c ≤ x.IW.length ∧
  0 < x.ib.toNat ∧ x.ib.toNat + 8 * x.IW.length < 2 ^ 64 ∧
  2 * x.c ≤ x.OW.length ∧ x.ob.toNat + 8 * x.OW.length < 2 ^ 64 ∧
  pre x x.n = x.c ∧ x.nPd < 2 ^ 64 ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧
  ∀ y, y < x.c → wn x.IW (x.oc + 10 * y + 9) < 2 ^ 32 ∧ (x.st.viewE? (wn x.IW (x.oc + 10 * y + 9))).isSome

/-! ### The find loop's fold -/

/-- `lastName` over the first `m` blocks. -/
def lastUpTo (x : Args) (w : BitVec 64) (m : Nat) : Option Nat :=
  (List.range m).foldl (fun acc y => if x.IW.getD (x.oc + 10 * y + 6) 0#64 = w then some y else acc) none

theorem lastName_eq (x : Args) (w : BitVec 64) : lastName x w = lastUpTo x w x.c := rfl

theorem lastUpTo_zero (x : Args) (w : BitVec 64) : lastUpTo x w 0 = none := rfl

theorem lastUpTo_succ (x : Args) (w : BitVec 64) (m : Nat) :
    lastUpTo x w (m + 1) =
      if x.IW.getD (x.oc + 10 * m + 6) 0#64 = w then some m else lastUpTo x w m := by
  simp only [lastUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lastUpTo_lt {x : Args} {w : BitVec 64} {m y : Nat} (h : lastUpTo x w m = some y) : y < m := by
  induction m with
  | zero => simp [lastUpTo_zero] at h
  | succ m ih =>
    rw [lastUpTo_succ] at h
    split at h
    · cases h; lia
    · have := ih h; lia

def optAddr (x : Args) : Option Nat → BitVec 64
  | some y => ctorAddr x y
  | none => 0#64

/-! ### ORD after the `k`-th store -/

/-- ORD with its first `k` entries placed. -/
def ordAt (x : Args) (k : Nat) : List (BitVec 64) :=
  x.OW.mapIdx fun j w =>
    if j % 2 = 0 ∧ j / 2 < k then (match lastName x w with | some y => ctorAddr x y | none => w) else w

theorem ordAt_c (x : Args) : ordAt x x.c = ctorsOut x := rfl

theorem ordAt_length (x : Args) (k : Nat) : (ordAt x k).length = x.OW.length := by
  simp [ordAt]

theorem ordAt_zero (x : Args) : ordAt x 0 = x.OW := by
  apply List.ext_getElem (by simp [ordAt])
  intro j h1 h2
  simp [ordAt]

theorem ordAt_getD_self (x : Args) {k : Nat} (hk : 2 * k < x.OW.length) :
    (ordAt x k).getD (2 * k) 0#64 = x.OW.getD (2 * k) 0#64 := by
  have h1 : 2 * k < (ordAt x k).length := by rw [ordAt_length]; exact hk
  rw [← List.getElem_eq_getD (h := h1), ← List.getElem_eq_getD (h := hk)]
  simp only [ordAt, List.getElem_mapIdx]
  rw [ite_eq_right (by lia)]

theorem ordAt_succ (x : Args) {k y : Nat} (hk : 2 * k < x.OW.length)
    (hy : lastName x (x.OW.getD (2 * k) 0#64) = some y) :
    (ordAt x k).set (2 * k) (ctorAddr x y) = ordAt x (k + 1) := by
  apply List.ext_getElem (by simp [ordAt])
  intro j h1 h2
  rw [List.getElem_set]
  simp only [ordAt, List.getElem_mapIdx]
  by_cases hj : 2 * k = j
  · subst hj
    rw [ite_eq_left rfl, ite_eq_left (by lia)]
    rw [← List.getElem_eq_getD (h := hk)] at hy
    rw [hy]
  · rw [ite_eq_right hj]
    by_cases hc : j % 2 = 0 ∧ j / 2 < k
    · rw [ite_eq_left hc, ite_eq_left (by lia)]
    · rw [ite_eq_right hc, ite_eq_right (by lia)]

theorem ordAt_getD_succ (x : Args) {k y : Nat} (hk : 2 * k < x.OW.length)
    (hy : lastName x (x.OW.getD (2 * k) 0#64) = some y) :
    (ordAt x (k + 1)).getD (2 * k) 0#64 = ctorAddr x y := by
  rw [← ordAt_succ x hk hy,
    ← List.getElem_eq_getD (h := by rw [List.length_set, ordAt_length]; exact hk), List.getElem_set_self]

/-! ### The prefix sums of the counts -/

theorem pre_zero (x : Args) : pre x 0 = 0 := rfl

theorem pre_succ (x : Args) (i : Nat) : pre x (i + 1) = pre x i + cnt x i := by
  simp only [pre, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem pre_mono (x : Args) {i i' : Nat} (h : i ≤ i') : pre x i ≤ pre x i' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pre_succ]; lia

theorem pre_add_lt (x : Args) {i j : Nat} (hi : i < x.n) (hj : j < cnt x i) : pre x i + j < pre x x.n := by
  have := pre_mono x (Nat.succ_le_of_lt hi)
  rw [pre_succ] at this
  lia

theorem cnt_lt (x : Args) (i : Nat) : cnt x i < 2 ^ 64 := (x.IW.getD (x.o + 20 * i + 4) 0#64).isLt

theorem bit0_clear {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 1#32 = 0#32) (hb : w.toNat.testBit 0 = true) :
    False := by
  have := congrArg (fun v => v.getLsbD 0) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at this
  rw [← BitVec.testBit_toNat, hb] at this
  exact absurd this (by decide)

theorem bit1_clear {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 2#32 = 0#32) (hb : w.toNat.testBit 1 = true) :
    False := by
  have := congrArg (fun v => v.getLsbD 1) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at this
  rw [← BitVec.testBit_toNat, hb] at this
  exact absurd this (by decide)

theorem ult_true {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

theorem ult_false {u v : BitVec 64} (h : u.ult v = false) : ¬u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

/-! ### The measure: the types left, then the constructors left, then the place in the constructor's step -/

/-- The width of one constructor's step (the find loop's `c + 1` heads, the cut before the call, the head). -/
abbrev wC (x : Args) : Nat := x.c + 4

/-- The width of one type's step. -/
abbrev wT (x : Args) : Nat := (2 ^ 64 + 1) * wC x

theorem meas_entry_type (n B : Nat) (hB : 0 < B) : (n - 0) * B + (B - 1) < (n + 1) * B := by
  rw [Nat.sub_zero, Nat.succ_mul]; lia

theorem meas_type_ctor (x : Args) (i : Nat) (O : Nat) :
    O + ((cnt x i - 0) * wC x + (x.c + 3)) < O + (wT x - 1) := by
  have h1 := cnt_lt x i
  have h2 : (cnt x i + 1) * wC x ≤ 2 ^ 64 * wC x := Nat.mul_le_mul_right _ (by lia)
  rw [Nat.succ_mul] at h2
  have h3 : wT x = 2 ^ 64 * wC x + wC x := by unfold wT; rw [Nat.succ_mul]
  rw [Nat.sub_zero]
  unfold wC at h2 h3 ⊢
  lia

theorem meas_noind_ctor (x : Args) (i j : Nat) (O : Nat) (hj : j < cnt x i) :
    O + ((cnt x i - (j + 1)) * wC x + (x.c + 3)) < O + ((cnt x i - j) * wC x) := by
  have e : cnt x i - j = (cnt x i - (j + 1)) + 1 := by lia
  rw [e, Nat.succ_mul]
  unfold wC
  lia

theorem meas_ctor_type (n i B r : Nat) (hB : 0 < B) (hi : i < n) :
    (n - (i + 1)) * B + (B - 1) < (n - i) * B + r := by
  have e : n - i = (n - (i + 1)) + 1 := by lia
  rw [e, Nat.succ_mul]
  lia

variable [XHost]

def pvCtorsC : Contract Args where
  pre x _ := Cells x x.OW
  args x t := ArgsOK x t
  acc x _ := X86WP.RdOK x.lr (8 * x.LR.length) ∧ X86WP.RdOK (x.S + 824#64) 8 ∧
    X86WP.WrOK x.ob (8 * x.OW.length) ∧ X86WP.RdOK x.ib (8 * x.IW.length) ∧
    X86WP.RdOK x.B (4 * x.us.length)
  post x _ _ := Cells x (ctorsOut x)
  res x _ _ := ∀ i, i < x.n → ∀ j, j < cnt x i → CtorOK x i j
  ends _ t a s := GiveUpAt t a s

/-- The stack reservation: four pushes and three 8-byte slots (56 bytes), then the call's return address (8 bytes);
the callee is a leaf (0). -/
abbrev D : Nat := 64

/-! ### The cut table -/

/-- The address of TYPE block `i`. -/
def tyAddr (x : Args) (i : Nat) : BitVec 64 := x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i))

/-- The name word ORD[2k] of the entry at hand (`k = pre i + j`). -/
abbrev wk (x : Args) (i j : Nat) : BitVec 64 := x.OW.getD (2 * (pre x i + j)) 0#64

inductive Cut | entry | type (i : Nat) | ctor (i j : Nat) | find (i j y : Nat) | noind (i j y : Nat)

/-- The registers of the frame at every cut after the prologue (`rsp` = the entry's `rsp - 56`). -/
def FrameRegs (x : Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13.toBitVec = x.lr ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 72

/-- Every listed constructor of the types before `i` checked. -/
def DoneTypes (x : Args) (i : Nat) : Prop := ∀ i', i' < i → ∀ j, j < cnt x i' → CtorOK x i' j

/-- At `pv_ctors__type`: types `0 .. i-1` done. -/
def TypeRegs (x : Args) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  FrameRegs x t s ∧ i ≤ x.n ∧ s.regs.rbx.toBitVec = tyAddr x i ∧
  X86WP.RdOK s.regs.rbx.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
  s.regs.rbp.toBitVec = x.ob + BitVec.ofNat 64 (16 * pre x i) ∧
  X86WP.WrOK s.regs.rbp.toBitVec (8 * (x.OW.length - 2 * pre x i)) ∧ DoneTypes x i

/-- At `pv_ctors__ctor`: type `i`'s constructors `0 .. j-1` done. -/
def CtorRegs (x : Args) (t : MachineData) (i j : Nat) (s : MachineData) : Prop :=
  FrameRegs x t s ∧ i < x.n ∧ j ≤ cnt x i ∧ s.regs.rbx.toBitVec = tyAddr x i ∧
  X86WP.RdOK s.regs.rbx.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
  s.regs.r12.toBitVec = BitVec.ofNat 64 j ∧
  s.regs.rbp.toBitVec = x.ob + BitVec.ofNat 64 (16 * (pre x i + j)) ∧
  X86WP.WrOK s.regs.rbp.toBitVec (8 * (x.OW.length - 2 * (pre x i + j))) ∧ DoneTypes x i ∧
  ∀ j', j' < j → CtorOK x i j'

/-- At `pv_ctors__find`: blocks `0 .. y-1` searched. -/
def FindRegs (x : Args) (t : MachineData) (i j y : Nat) (s : MachineData) : Prop :=
  CtorRegs x t i j s ∧ j < cnt x i ∧ y ≤ x.c ∧ s.regs.rax.toBitVec = wk x i j ∧
  s.regs.rsi.toBitVec = ctorAddr x y ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 (x.c - y) ∧
  s.regs.r8.toBitVec = optAddr x (lastUpTo x (wk x i j) y) ∧
  X86WP.RdOK s.regs.rsi.toBitVec (8 * (x.IW.length - (x.oc + 10 * y)))

/-- The checks of the flags word done (`CtorOK`'s first two clauses for block `y`). -/
def FlagsOK (x : Args) (i j y : Nat) : Prop :=
  ((wn x.IW (x.oc + 10 * y)).testBit 0 = true → wn x.IW (x.oc + 10 * y + 1) = j) ∧
  ((wn x.IW (x.oc + 10 * y)).testBit 1 = true →
    x.IW.getD (x.oc + 10 * y + 2) 0#64 = x.IW.getD (x.o + 20 * i + 10) 0#64)

/-- At `pv_ctors__noinduct`: block `y` found and placed, its flags checked. -/
def NoindRegs (x : Args) (t : MachineData) (i j y : Nat) (s : MachineData) : Prop :=
  CtorRegs x t i j s ∧ j < cnt x i ∧ lastName x (wk x i j) = some y ∧ y < x.c ∧
  s.regs.r8.toBitVec = ctorAddr x y ∧
  X86WP.RdOK s.regs.r8.toBitVec (8 * (x.IW.length - (x.oc + 10 * y))) ∧ FlagsOK x i j y

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pv_ctors" | .type _ => "pv_ctors__type" | .ctor _ _ => "pv_ctors__ctor"
    | .find _ _ _ => "pv_ctors__find" | .noind _ _ _ => "pv_ctors__noinduct"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ ArgsOK x s ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 64#64) 72
    | .type i => fun s => TypeRegs x t i s
    | .ctor i j => fun s => CtorRegs x t i j s
    | .find i j y => fun s => FindRegs x t i j y s
    | .noind i j y => fun s => NoindRegs x t i j y s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) 64 ∗
        ((x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ (x.ob ↦₆₄* x.OW) ∗ (x.ib ↦₆₄* x.IW) ∗
          (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R))
    | .type i => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (x.n - i)) ∗
        memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.nPd) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ (x.ob ↦₆₄* ordAt x (pre x i)) ∗ (x.ib ↦₆₄* x.IW) ∗
          (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R))
    | .ctor i j => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (x.n - i)) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.IW.getD (x.o + 20 * i + 4) 0#64) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.nPd) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ (x.ob ↦₆₄* ordAt x (pre x i + j)) ∗
          (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R))
    | .find i j _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (x.n - i)) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.IW.getD (x.o + 20 * i + 4) 0#64) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.nPd) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ (x.ob ↦₆₄* ordAt x (pre x i + j)) ∗
          (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R))
    | .noind i j _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (x.n - i)) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.IW.getD (x.o + 20 * i + 4) 0#64) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.nPd) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ (x.ob ↦₆₄* ordAt x (pre x i + j + 1)) ∗
          (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ R))
  meas
    | .entry => fun _ => (x.n + 1) * wT x
    | .type i => fun _ => (x.n - i) * wT x + (wT x - 1)
    | .ctor i j => fun _ => (x.n - i) * wT x + ((cnt x i - j) * wC x + (x.c + 3))
    | .find i j y => fun _ => (x.n - i) * wT x + ((cnt x i - j) * wC x + (x.c - y + 2))
    | .noind i j _ => fun _ => (x.n - i) * wT x + ((cnt x i - j) * wC x)

/-- The access facts of the contract, at their bases. -/
abbrev Acc (x : Args) : Prop :=
  X86WP.RdOK x.lr (8 * x.LR.length) ∧ X86WP.RdOK (x.S + 824#64) 8 ∧
    X86WP.WrOK x.ob (8 * x.OW.length) ∧ X86WP.RdOK x.ib (8 * x.IW.length) ∧
    X86WP.RdOK x.B (4 * x.us.length)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (hS : Static x) (hac : Acc x) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pvCtorsC.Outcome D x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, h14, h15, -⟩, hstk⟩ := hpre
  have hlr : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.LR.length) := by rw [hdi]; exact hac.1
  have hsb : X86WP.RdOK (s.regs.r14.toBitVec + 824#64) 8 := by rw [h14]; exact hac.2.1
  have hl12 : x.LR.length = 12 := hS.1
  rw [← hdi, ← h14]
  xrun hk
  obtain ⟨hl12, hL2, hL3, hL4, hL5, hon, hoc, hib0, hib, hOW, hob, hpn, hnpd, hwf, harena, hty⟩ := hS
  have hrsp : (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xcut (.type 0)
  · refine ⟨⟨?_, hrsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hdi, ?_⟩, Nat.zero_le _, ?_, ?_, ?_, ?_,
      fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
      rw [← hsp, BitVec.sub_add_cancel]
    · show WrOK (s.regs.rsp.toBitVec - 56#64 - 8#64) 72
      rw [show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact hstk
    · show x.LR.getD 2 0#64 = tyAddr x 0
      rw [hL2]; simp [tyAddr]
    · show RdOK (x.LR.getD 2 0#64) (8 * (x.IW.length - (x.o + 20 * 0)))
      rw [hL2]
      exact hac.2.2.2.1.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
    · show x.ob = x.ob + BitVec.ofNat 64 (16 * pre x 0)
      simp [pre_zero]
    · show WrOK x.ob (8 * (x.OW.length - 2 * pre x 0))
      simpa [pre_zero] using hac.2.2.1
  · rw [pre_zero, ordAt_zero, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hsi, ← hdi, ← h14,
      Nat.sub_zero, ← hL3]
    xsep hm
  · exact meas_entry_type _ _ (by unfold wT wC; lia)

/-- A load fact stated at the current memory of a `wpS` goal (its assertion read from the goal). -/
theorem wpS_have_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {addr v : BitVec 64} (hrd : X86WP.MemRd (SepProp.Satisfies P) addr .W64 v)
    (h : X86WP.MemRd (SepProp.Satisfies P) addr .W64 v → X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := h hrd

omit [XHost] in
/-- `rd_word` with the value named. -/
theorem rd_word_eq {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : Q ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) {addr v : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (hv : ws.getD j 0#64 = v) : X86WP.MemRd (SepProp.Satisfies Q) addr .W64 v :=
  hv ▸ rd_word h j hj haddr

omit [XHost] in
/-- The stack reservation of 64 bytes below the entry's `rsp` (`sp + 56`), as eight 8-byte regions. -/
theorem frame_grant (sp : BitVec 64) :
    memRegion (sp + 56#64 - BitVec.ofNat 64 64) 64 =
      memRegion (sp - 8#64) 8 ∗ memRegion sp 8 ∗ memRegion (sp + 8#64) 8 ∗ memRegion (sp + 16#64) 8 ∗
      memRegion (sp + 24#64) 8 ∗ memRegion (sp + 32#64) 8 ∗ memRegion (sp + 40#64) 8 ∗ memRegion (sp + 48#64) 8 := by
  have e0 : sp + 56#64 - BitVec.ofNat 64 64 = sp - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have s1 := memRegion_split (sp - 8#64) 8 56 (by decide)
  have s2 := memRegion_split (sp - 8#64 + BitVec.ofNat 64 8) 8 48 (by decide)
  have s3 := memRegion_split (sp - 8#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 40 (by decide)
  have s4 := memRegion_split (sp - 8#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 32
    (by decide)
  have s5 := memRegion_split (sp - 8#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
    BitVec.ofNat 64 8) 8 24 (by decide)
  have s6 := memRegion_split (sp - 8#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
    BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 16 (by decide)
  have s7 := memRegion_split (sp - 8#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
    BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8 (by decide)
  rw [show 8 + 56 = 64 from rfl] at s1
  rw [show 8 + 48 = 56 from rfl] at s2
  rw [show 8 + 40 = 48 from rfl] at s3
  rw [show 8 + 32 = 40 from rfl] at s4
  rw [show 8 + 24 = 32 from rfl] at s5
  rw [show 8 + 16 = 24 from rfl] at s6
  rw [show 8 + 8 = 16 from rfl] at s7
  rw [e0, s1, s2, s3, s4, s5, s6, s7]
  have a1 : sp - 8#64 + BitVec.ofNat 64 8 = sp := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1]
  have a2 : sp + BitVec.ofNat 64 8 = sp + 8#64 := rfl
  rw [a2]
  have a3 : sp + 8#64 + BitVec.ofNat 64 8 = sp + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a3]
  have a4 : sp + 16#64 + BitVec.ofNat 64 8 = sp + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a4]
  have a5 : sp + 24#64 + BitVec.ofNat 64 8 = sp + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a5]
  have a6 : sp + 32#64 + BitVec.ofNat 64 8 = sp + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a6]
  have a7 : sp + 40#64 + BitVec.ofNat 64 8 = sp + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a7]

/-- A return of `pv_ctors`: what the contract's outcome asks. -/
theorem ctors_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ∀ i, i < x.n → ∀ j, j < cnt x i → CtorOK x i j)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 64) 64 ∗
      (Cells x (ctorsOut x) ∗ R)) :
    pvCtorsC.Outcome D x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_type {k : Nat} (hk : XInfixAt code k) (x : Args) (hS : Static x) (_hac : Acc x) (R : SepProp)
    (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (pvCtorsC.Outcome D x R ra t) (.type i) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hbx, hrbx, hbp, hrbp, hdone⟩ := hpre
  obtain ⟨hl12, hL2, hL3, hL4, hL5, hon, hoc, hib0, hib, hOW, hob, hpn, hnpd, hwf, harena, hty⟩ := hS
  xstep 4
  focus xrun hk
  rotate_left 1
  ·
    have hne : (BitVec.ofNat 64 (x.n - i) == 0#64) = false := by assumption
    have hlt : i < x.n := by have := bne_zero_of (by lia) hne; lia
    refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.o + 20 * i + 4) (by lia)
      (addr := s.regs.rbx.toBitVec + 32#64)
      (by rw [hbx, tyAddr, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addr_add,
        show 8 * (x.o + 20 * i) + 32 = 8 * (x.o + 20 * i + 4) by lia])) fun r0 => ?_
    xrun hk
    xcut (.ctor i 0)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hlt, Nat.zero_le _, hbx, hrbx, rfl,
        by rw [hbp, Nat.add_zero], by rw [Nat.add_zero]; exact hrbp, hdone, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
    · rw [Nat.add_zero]
      xsep hm
    · exact meas_type_ctor x i _
  ·
    have hz : BitVec.ofNat 64 (x.n - i) = 0#64 := by assumption
    have hin' : i = x.n := by have := eq_zero_of (by lia) hz; lia
    subst hin'
    xend
    refine ctors_ret (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hdone ?_
    show m ⊨ _
    rw [hsp, frame_grant, ← ordAt_c, ← hpn]
    simp only [Cells]
    xsep hm

theorem r_ctor {k : Nat} (hk : XInfixAt code k) (x : Args) (hS : Static x) (hac : Acc x) (R : SepProp)
    (ra : Int64) (t : MachineData) (i j : Nat) :
    (cuts x R ra t).Region (pvCtorsC.Outcome D x R ra t) (.ctor i j) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hjc, hbx, hrbx, h12, hbp, hrbp, hdone, hdj⟩ := hpre
  obtain ⟨hl12, hL2, hL3, hL4, hL5, hon, hoc, hib0, hib, hOW, hob, hpn, hnpd, hwf, harena, hty⟩ := hS
  have hlr : X86WP.RdOK s.regs.r13.toBitVec (8 * x.LR.length) := by rw [h13]; exact hac.1
  have hj64 : j < 2 ^ 64 := by have := cnt_lt x i; lia
  rw [← h13]
  xstep 3
  focus xrun hk
  rotate_left 1
  ·
    have hult : s.regs.r12.toBitVec.ult (x.IW.getD (x.o + 20 * i + 4) 0#64) = true := by assumption
    have hlt : j < cnt x i := by
      have := ult_true hult; rw [h12, ofNat_toNat_lt hj64] at this
      have e : cnt x i = (x.IW.getD (x.o + 20 * i + 4) 0#64).toNat := rfl
      lia
    have hk2 : 2 * (pre x i + j) < x.OW.length := by have := pre_add_lt x hin hlt; lia
    refine wpS_have_rd (rd_word_eq (a := x.ob) (ws := ordAt x (pre x i + j)) (by xent) (2 * (pre x i + j))
      (by rw [ordAt_length]; lia) (addr := s.regs.rbp.toBitVec) (v := wk x i j)
      (by rw [hbp, show 8 * (2 * (pre x i + j)) = 16 * (pre x i + j) by lia])
      (ordAt_getD_self x hk2)) fun r0 => ?_
    xrun hk
    xcut (.find i j 0)
    · refine ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hjc, hbx, hrbx, h12, hbp, hrbp, hdone, hdj⟩,
        hlt, Nat.zero_le _, rfl, ?_, ?_, rfl, ?_⟩
      · show x.LR.getD 4 0#64 = ctorAddr x 0
        rw [hL4]; simp [ctorAddr]
      · show x.LR.getD 5 0#64 = BitVec.ofNat 64 (x.c - 0)
        rw [hL5, Nat.sub_zero]
      · show RdOK (x.LR.getD 4 0#64) (8 * (x.IW.length - (x.oc + 10 * 0)))
        rw [hL4]
        exact hac.2.2.2.1.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
    · rw [h13] at hm
      xsep hm
    · lia
  ·
    have hult : s.regs.r12.toBitVec.ult (x.IW.getD (x.o + 20 * i + 4) 0#64) = false := by assumption
    have hje : j = cnt x i := by
      have := ult_false hult; rw [h12, ofNat_toNat_lt hj64] at this
      have e : cnt x i = (x.IW.getD (x.o + 20 * i + 4) 0#64).toNat := rfl
      lia
    have hni : x.n - i < 2 ^ 64 := by lia
    xcut (.type (i + 1))
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, ?_, ?_, ?_, ?_, ?_⟩
      · show s.regs.rbx.toBitVec + 160#64 = _
        rw [hbx, tyAddr, tyAddr, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, addr_add,
          show 8 * (x.o + 20 * i) + 160 = 8 * (x.o + 20 * (i + 1)) by lia]
      · exact hrbx.within (by
          rw [X86WP.bv_add_sub_cancel_left, show (160#64 : BitVec 64).toNat = 160 from rfl]; lia)
      · show s.regs.rbp.toBitVec = _
        rw [hbp, pre_succ, ← hje]
      · show WrOK s.regs.rbp.toBitVec _
        rw [pre_succ, ← hje]; exact hrbp
      · intro i' hi' j' hj'
        rcases Nat.lt_or_ge i' i with h | h
        · exact hdone i' h j' hj'
        · have e : i' = i := by lia
          subst e; exact hdj j' (by lia)
    · rw [h13] at hm
      rw [pre_succ, ← hje, show x.n - (i + 1) = x.n - i - 1 by lia, ← sub_one_ofNat hni (by lia)]
      xsep hm
    · exact meas_ctor_type _ _ _ _ (by unfold wT wC; lia) (by lia)

/-- A store fact stated at the current memory of a `wpS` goal (its assertion read from the goal). -/
theorem wpS_have_wr {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} {addr v : BitVec 64}
    (hwr : X86WP.MemWr (SepProp.Satisfies P) addr .W64 v (SepProp.Satisfies P'))
    (h : X86WP.MemWr (SepProp.Satisfies P) addr .W64 v (SepProp.Satisfies P') →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := h hwr

omit [XHost] in
/-- A word store at word `j` of a word list, the list after the store named. -/
theorem wr_word {Q F : SepProp} {a : BitVec 64} {ws ws' : List (BitVec 64)} (h : Q ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) (h8 : 8 * j < 2 ^ 64) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (v : BitVec 64) (hws : ws.set j v = ws') :
    X86WP.MemWr (SepProp.Satisfies Q) addr .W64 v (SepProp.Satisfies ((a ↦₆₄* ws') ∗ F)) := by
  subst haddr hws
  have hk : (a + BitVec.ofNat 64 (8 * j) - a).toNat = 8 * j := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
  have := ConLecheX86.Prove.Store.MemWr.of_words64_in (v := v) h hk (by lia) (by lia)
  rwa [show 8 * j / 8 = j by lia] at this

theorem giveup_out {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : pvCtorsC.Outcome D x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem any_frame {A R : SepProp} {m : DataMem} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact any_frame hm

/-- A give-up's memory: every part but the frame `R` dropped into `anyHeap`. -/
macro "xanyR" h:ident : tactic =>
  `(tactic| (have h1 := any_frame $h; (repeat (replace h1 := any_absorb h1)); exact h1))

/-- The block `b5` (`pv_ctors__found`) in the code. -/
theorem at_b5 {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b5 (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4) := by
  unfold code at hk
  iterate 4 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

set_option maxHeartbeats 1000000 in
theorem r_find {k : Nat} (hk : XInfixAt code k) (x : Args) (hS : Static x) (hac : Acc x) (R : SepProp)
    (ra : Int64) (t : MachineData) (i j y : Nat) :
    (cuts x R ra t).Region (pvCtorsC.Outcome D x R ra t) (.find i j y) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hjc, hbx, hrbx, h12, hbp, hrbp, hdone, hdj⟩,
    hlt, hyc, hax, hsi, hdi, hr8, hrsi⟩ := hpre
  obtain ⟨hl12, hL2, hL3, hL4, hL5, hon, hoc, hib0, hib, hOW, hob, hpn, hnpd, hwf, harena, hty⟩ := hS
  have hk2 : 2 * (pre x i + j) < x.OW.length := by have := pre_add_lt x hin hlt; lia
  xstep 3
  refine X86WP.Loop.exit_goto_at (at_b5 hk) (X86WP.Loop.label_head (at_b5 hk) rfl) rfl ?_
  focus xstep 3
  rotate_right 1
  ·
    have hnz : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    rw [hdi] at hnz
    have hy : y < x.c := by have := bne_zero_of (by lia) hnz; lia
    refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.oc + 10 * y + 6) (by lia)
      (addr := s.regs.rsi.toBitVec + 48#64) (by rw [hsi, ctorAddr, show (48#64 : BitVec 64) = BitVec.ofNat 64 48
        from rfl, addr_add, show 8 * (x.oc + 10 * y) + 48 = 8 * (x.oc + 10 * y + 6) by lia])) fun r0 => ?_
    have hy1 : s.regs.rsi.toBitVec + 80#64 = ctorAddr x (y + 1) := by
      rw [hsi, ctorAddr, ctorAddr, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, addr_add,
        show 8 * (x.oc + 10 * y) + 80 = 8 * (x.oc + 10 * (y + 1)) by lia]
    have hd1 : s.regs.rdi.toBitVec - 1#64 = BitVec.ofNat 64 (x.c - (y + 1)) := by
      rw [hdi, sub_one_ofNat (by lia) (by lia), show x.c - y - 1 = x.c - (y + 1) by lia]
    have hrs1 : RdOK (s.regs.rsi.toBitVec + 80#64) (8 * (x.IW.length - (x.oc + 10 * (y + 1)))) :=
      hrsi.within (by rw [X86WP.bv_add_sub_cancel_left, show (80#64 : BitVec 64).toNat = 80 from rfl]; lia)
    xrun hk
    ·
      have hne : (s.regs.rax.toBitVec == x.IW.getD (x.oc + 10 * y + 6) 0#64) = false := by assumption
      xcut (.find i j (y + 1))
      · refine ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hjc, hbx, hrbx, h12, hbp, hrbp, hdone, hdj⟩,
          hlt, hy, hax, hy1, hd1, ?_, hrs1⟩
        rw [hr8, lastUpTo_succ, ite_eq_right]
        intro he
        rw [hax, ← he] at hne
        simp at hne
      · exact hm
      · lia
    ·
      have heq : s.regs.rax.toBitVec = x.IW.getD (x.oc + 10 * y + 6) 0#64 := by assumption
      xcut (.find i j (y + 1))
      · refine ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hjc, hbx, hrbx, h12, hbp, hrbp, hdone, hdj⟩,
          hlt, hy, hax, hy1, hd1, ?_, hrs1⟩
        show s.regs.rsi.toBitVec = _
        rw [lastUpTo_succ, ite_eq_left (by rw [← heq, hax]), hsi]
        rfl
      · exact hm
      · lia
  ·
    xend
    exact giveup_out (Or.inr (Or.inl rfl)) h14 h15 hdf hkept (by xanyR hm)
  ·
    have hnz8 : (s.regs.r8.toBitVec == 0#64) = false := by assumption
    have hz : s.regs.rdi.toBitVec = 0#64 := by assumption
    rw [hdi] at hz
    have hyc' : y = x.c := by have := eq_zero_of (by lia) hz; lia
    subst hyc'
    rw [hr8] at hnz8
    obtain ⟨y', hy'⟩ : ∃ y', lastName x (wk x i j) = some y' := by
      cases h : lastUpTo x (wk x i j) x.c with
      | none => rw [h] at hnz8; exact absurd hnz8 (by simp [optAddr])
      | some y' => exact ⟨y', h⟩
    have hy'c : y' < x.c := lastUpTo_lt hy'
    have hr8' : s.regs.r8.toBitVec = ctorAddr x y' := by rw [hr8, ← lastName_eq, hy']; rfl
    refine wpS_have_wr (wr_word (a := x.ob) (ws := ordAt x (pre x i + j)) (ws' := ordAt x (pre x i + j + 1))
      (by xent) (2 * (pre x i + j)) (by rw [ordAt_length]; lia) (by lia) (addr := s.regs.rbp.toBitVec)
      (by rw [hbp, show 8 * (2 * (pre x i + j)) = 16 * (pre x i + j) by lia]) (s.regs.r8.toBitVec)
      (by rw [hr8']; exact ordAt_succ x hk2 hy')) fun w0 => ?_
    xstep 1
    have hy9 := (hty y' hy'c)
    have hrr8 : RdOK s.regs.r8.toBitVec (8 * (x.IW.length - (x.oc + 10 * y'))) := by
      rw [hr8']; exact hac.2.2.2.1.within (by rw [ctorAddr, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
    refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.oc + 10 * y') (by lia)
      (addr := s.regs.r8.toBitVec) (by rw [hr8', ctorAddr])) fun r1 => ?_
    refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.oc + 10 * y' + 1) (by lia)
      (addr := s.regs.r8.toBitVec + 8#64) (by rw [hr8', ctorAddr, show (8#64 : BitVec 64) = BitVec.ofNat 64 8
        from rfl, addr_add, show 8 * (x.oc + 10 * y') + 8 = 8 * (x.oc + 10 * y' + 1) by lia])) fun r2 => ?_
    refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.oc + 10 * y' + 2) (by lia)
      (addr := s.regs.r8.toBitVec + 16#64) (by rw [hr8', ctorAddr, show (16#64 : BitVec 64) = BitVec.ofNat 64 16
        from rfl, addr_add, show 8 * (x.oc + 10 * y') + 16 = 8 * (x.oc + 10 * y' + 2) by lia])) fun r3 => ?_
    refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.o + 20 * i + 10) (by lia)
      (addr := s.regs.rbx.toBitVec + 80#64) (by rw [hbx, tyAddr, show (80#64 : BitVec 64) = BitVec.ofNat 64 80
        from rfl, addr_add, show 8 * (x.o + 20 * i) + 80 = 8 * (x.o + 20 * i + 10) by lia])) fun r4 => ?_
    have hj64 : j < 2 ^ 64 := by have := cnt_lt x i; lia
    xrun hk
    all_goals first
      | (xend
         exact giveup_out (Or.inr (Or.inl rfl)) h14 h15 hdf hkept (by xanyR hm))
      | (xcut (.noind i j y')
         · refine ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hjc, hbx, hrbx, h12, hbp, hrbp, hdone, hdj⟩,
             hlt, hy', hy'c, hr8', hrr8, fun hb => ?_, fun hb => ?_⟩
           · first
             | (exfalso; exact bit0_clear (by assumption) hb)
             | (have he : s.regs.r12.toBitVec = x.IW.getD (x.oc + 10 * y' + 1) 0#64 := by assumption
                rw [h12] at he
                show (x.IW.getD (x.oc + 10 * y' + 1) 0#64).toNat = j
                rw [← he]; exact ofNat_toNat_lt hj64)
           · first
             | (exfalso; exact bit1_clear (by assumption) hb)
             | (have he : x.IW.getD (x.o + 20 * i + 10) 0#64 = x.IW.getD (x.oc + 10 * y' + 2) 0#64 := by
                  assumption
                exact he.symm)
         · xsep hm
         · lia)

theorem r_noind {k : Nat} (hk : XInfixAt code k) (x : Args) (hS : Static x) (hac : Acc x) (R : SepProp)
    (ra : Int64) (t : MachineData) (ht15 : t.regs.r15.toBitVec = x.B)
    (hte : ConLecheX86.F2.Prove.F1.PvTele.pvTeleC.Meets 0 (Kraken.Labels.label! "pv_tele")) (i j y : Nat) :
    (cuts x R ra t).Region (pvCtorsC.Outcome D x R ra t) (.noind i j y) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, h13, hstk⟩, hin, hjc, hbx, hrbx, h12, hbp, hrbp, hdone, hdj⟩,
    hlt, hy, hyc, hr8, hrr8, hfl⟩ := hpre
  obtain ⟨hl12, hL2, hL3, hL4, hL5, hon, hoc, hib0, hib, hOW, hob, hpn, hnpd, hwf, harena, hty⟩ := hS
  have hk2 : 2 * (pre x i + j) < x.OW.length := by have := pre_add_lt x hin hlt; lia
  have hy9 := hty y hyc
  refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.oc + 10 * y + 9) (by lia)
    (addr := s.regs.r8.toBitVec + 72#64) (by rw [hr8, ctorAddr, show (72#64 : BitVec 64) = BitVec.ofNat 64 72
      from rfl, addr_add, show 8 * (x.oc + 10 * y) + 72 = 8 * (x.oc + 10 * y + 9) by lia])) fun r0 => ?_
  xrun hk
  xcallH hte with (⟨x.B, x.us, x.st, wn x.IW (x.oc + 10 * y + 9)⟩ : ConLecheX86.F2.Prove.F1.PvTele.Args)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F1.PvTele.pvTeleC]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, hy9.1, hwf, harena, hy9.2⟩
    · show s.regs.r15.toBitVec = x.B
      rw [h15, ht15]
    · show x.IW.getD (x.oc + 10 * y + 9) 0#64 = BitVec.ofNat 64 (x.IW.getD (x.oc + 10 * y + 9) 0#64).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  case hacc => exact hac.2.2.2.2
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    unfold StackAt
    rw [e]
    exact ⟨X86WP.RdOK.within_wr hstk (by rw [BitVec.sub_self]; simp), hstk.within (by rw [BitVec.sub_self]; simp)⟩
  case hend =>
    intro ra' a' s' hends hm'
    refine X86WP.Runs.done (Or.inl (giveup_out hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
      hends.2.2.2.1 ⟨hends.2.2.2.2.1.trans hkept.1, hends.2.2.2.2.2.1.trans hkept.2.1,
        hends.2.2.2.2.2.2.1.trans hkept.2.2.1, hends.2.2.2.2.2.2.2.trans hkept.2.2.2⟩ ?_))
    have h1 := hm'
    repeat (replace h1 := any_absorb h1)
    exact h1
  case hret =>
    intro s' hres
    obtain ⟨len, hlen, hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec.toNat = len := hrax
    have hrc : RdOK (ctorAddr x y) (8 * (x.IW.length - (x.oc + 10 * y))) := hr8 ▸ hrr8
    xstep 2
    ·
      xend
      exact giveup_out (Or.inr (Or.inl rfl)) h14 h15 rfl hkept (by xanyR hm)
    · have hnb : s'.regs.rax.toBitVec.ult (BitVec.ofNat 64 x.nPd) = false := by assumption
      have hge : x.nPd ≤ len := by
        have := ult_false hnb; rw [ofNat_toNat_lt hnpd] at this; lia
      refine wpS_have_rd (rd_word_eq (a := x.ob) (ws := ordAt x (pre x i + j + 1)) (by xent) (2 * (pre x i + j))
        (by rw [ordAt_length]; lia) (addr := s.regs.rbp.toBitVec) (v := ctorAddr x y)
        (by rw [hbp, show 8 * (2 * (pre x i + j)) = 16 * (pre x i + j) by lia])
        (ordAt_getD_succ x hk2 hy)) fun r1 => ?_
      refine wpS_have_rd (rd_word (a := x.ib) (ws := x.IW) (by xent) (x.oc + 10 * y + 7) (by lia)
        (addr := ctorAddr x y + 56#64) (by rw [ctorAddr, show (56#64 : BitVec 64) = BitVec.ofNat 64 56
          from rfl, addr_add, show 8 * (x.oc + 10 * y) + 56 = 8 * (x.oc + 10 * y + 7) by lia])) fun r2 => ?_
      xrun hk
      ·
        xend
        exact giveup_out (Or.inr (Or.inl rfl)) h14 h15 rfl hkept (by xanyR hm)
      ·
        have heq : s'.regs.rax.toBitVec - BitVec.ofNat 64 x.nPd = x.IW.getD (x.oc + 10 * y + 7) 0#64 := by
          assumption
        have hw7 : x.nPd + wn x.IW (x.oc + 10 * y + 7) = len := by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_sub, ofNat_toNat_lt hnpd] at this
          show x.nPd + (x.IW.getD (x.oc + 10 * y + 7) 0#64).toNat = len
          have ha := s'.regs.rax.toBitVec.isLt
          lia
        have hok : CtorOK x i j := ⟨y, hy, hfl.1, hfl.2, len, hlen, hw7⟩
        xcut (.ctor i (j + 1))
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, h13, hstk⟩, hin, hlt, hbx, hrbx, ?_, ?_, ?_, hdone, ?_⟩
          · show s.regs.r12.toBitVec + 1#64 = _
            rw [h12, BitVec.ofNat_add_ofNat]
          · show s.regs.rbp.toBitVec + 16#64 = _
            rw [hbp, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add,
              show 16 * (pre x i + j) + 16 = 16 * (pre x i + (j + 1)) by lia]
          · have hk3 := pre_add_lt x hin hlt
            exact hrbp.within (by
              rw [X86WP.bv_add_sub_cancel_left, show (16#64 : BitVec 64).toNat = 16 from rfl]; lia)
          · intro j' hj'
            rcases Nat.lt_or_ge j' j with h | h
            · exact hdj j' h
            · have e : j' = j := by lia
              subst e; exact hok
        · simp only [ConLecheX86.F2.Prove.F1.PvTele.pvTeleC] at hm
          rw [show pre x i + (j + 1) = pre x i + j + 1 by lia]
          xsep hm
        · exact meas_noind_ctor x i j _ hlt

/-- **`pv_ctors` meets its contract** on every host that holds its code and `pv_tele`'s, at every placement:
`pv_tele` is used only through its contract. -/
theorem pvCtors_meets_code {k : Nat} (hk : XInfixAt code k)
    (hte : ConLecheX86.F2.Prove.F1.PvTele.pvTeleC.Meets 0 (Kraken.Labels.label! "pv_tele")) :
    pvCtorsC.Meets D (Kraken.Labels.label! "pv_ctors") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hS : Static x := hargs.2.2.2.2
  have ht15 : t.regs.r15.toBitVec = x.B := hargs.2.2.2.1
  simp only [pvCtorsC, Cells, SepProp.sepConj_assoc] at hmem
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x hS hacc R ra t
      | .type i => r_type hk x hS hacc R ra t i
      | .ctor i j => r_ctor hk x hS hacc R ra t i j
      | .find i j y => r_find hk x hS hacc R ra t i j y
      | .noind i j y => r_noind hk x hS hacc R ra t ht15 hte i j y)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hstk.2⟩ hmem

end ConLecheX86.F2.Prove.F1.PvCtors
