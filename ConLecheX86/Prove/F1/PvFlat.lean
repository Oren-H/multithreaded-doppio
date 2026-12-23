import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.F1Ind
import ConLecheX86.Prove.F1.PvFlatLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvFlat

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pv_flat:
  movq 16(%rdi), %r8
  movq 24(%rdi), %r9
  movq 40(%rdi), %r10
  movq 824(%r14), %r11
  xorl %ecx, %ecx
  xorl %edx, %edx⸩

def b1 : Program := ⸨prog|
pv_flat__type:
  cmpq %r9, %rcx
  jae pv_flat__count
  lea 24(%r8), %rax
  movq (%rax), %rsi
  movq 8(%rax), %rdi⸩

def b2 : Program := ⸨prog|
pv_flat__ctor:
  testq %rdi, %rdi
  jz pv_flat__next
  cmpq %r10, %rdx
  jae cl_reject
  movq 832(%r14), %rax
  subq %r11, %rax
  cmpq $16, %rax
  jb cl_exhausted
  movq (%rsi), %rax
  movq %rax, (%r11)
  movq %rcx, 8(%r11)
  addq $16, %r11
  addq $1, %rdx
  addq $8, %rsi
  subq $1, %rdi
  jmp pv_flat__ctor⸩

def b3 : Program := ⸨prog|
pv_flat__next:
  addq $160, %r8
  addq $1, %rcx
  jmp pv_flat__type⸩

def b4 : Program := ⸨prog|
pv_flat__count:
  cmpq %r10, %rdx
  jnz cl_reject
  movq 824(%r14), %rsi⸩

def b5 : Program := ⸨prog|
pv_flat__outer:
  cmpq %r11, %rsi
  jz pv_flat__ret
  movq (%rsi), %rax
  lea 16(%rsi), %rdi⸩

def b6 : Program := ⸨prog|
pv_flat__inner:
  cmpq %r11, %rdi
  jz pv_flat__onext
  cmpq (%rdi), %rax
  jz cl_reject
  addq $16, %rdi
  jmp pv_flat__inner⸩

def b7 : Program := ⸨prog|
pv_flat__onext:
  addq $16, %rsi
  jmp pv_flat__outer⸩

def b8 : Program := ⸨prog|
pv_flat__ret:
  ret⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_flat := by rfl

/-- The ghost values of a call: LREC (address, its 12 words), the state block `S` (`r14`) with the ORD base and
limit words (`S_ORD_BASE` 824, `S_ORD_LIMIT` 832), ORD (base `ob`, its words `OW`, the limit `ob + 8 |OW|`),
INDBUF (base, words) with the TYPE blocks at word offset `o` (`n` of them), the constructor count `c`, LISTBUF
(base, words), and the word offsets `ols` of the types' `ctors` lists in LISTBUF. -/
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
  c : Nat
  lb : BitVec 64
  LW : List (BitVec 64)
  ols : List Nat

/-- The length of type `i`'s `ctors` list (`IT_CTORS` + 8 = word 4 of a TYPE block). -/
def cnt (x : Args) (i : Nat) : Nat := wn x.IW (x.o + 20 * i + 4)

/-- The listed constructors' words, type by type (validateIndH's `listed.flatten`, as words). -/
def flatW (x : Args) : List (BitVec 64) :=
  (List.range x.n).flatMap fun i => (x.LW.drop (x.ols.getD i 0)).take (cnt x i)

/-- The index of the type that lists each entry of `flatW`. -/
def tix (x : Args) : List Nat :=
  (List.range x.n).flatMap fun i => List.replicate (cnt x i) i

/-- ORD after the call: the pairs (`flatW[k]`, `tix[k]`) for `k < c` (`OD_CTOR`, `OD_TYPE`), the rest unchanged. -/
def ordOut (x : Args) : List (BitVec 64) :=
  ((List.range x.c).flatMap fun k => [(flatW x).getD k 0#64, BitVec.ofNat 64 ((tix x).getD k 0)]) ++
    x.OW.drop (2 * x.c)

/-- What the caller gives: `rdi` LREC, whose words `LR_F0`, `LR_F1`, `LR_F3` (words 2, 3, 5) are the TYPE blocks,
their number and the constructor count; `r14` the state block; each type's `ctors` field (words 3, 4: pointer and
count) a list of LISTBUF at word offset `ols[i]`; ORD does not wrap around the address space. -/
def ArgsOK (x : Args) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.lr ∧ s.regs.r14.toBitVec = x.S ∧
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.n ∧ x.LR.getD 5 0#64 = BitVec.ofNat 64 x.c ∧ x.c < 2 ^ 64 ∧
  x.o + 20 * x.n ≤ x.IW.length ∧ 8 * x.IW.length < 2 ^ 64 ∧ 8 * x.LW.length < 2 ^ 64 ∧
  x.ob.toNat + 8 * x.OW.length < 2 ^ 64 ∧ x.ols.length = x.n ∧
  ∀ i, i < x.n → x.IW.getD (x.o + 20 * i + 3) 0#64 = x.lb + BitVec.ofNat 64 (8 * x.ols.getD i 0) ∧
    x.ols.getD i 0 + cnt x i ≤ x.LW.length

/-- The memory of a call, with ORD's words `W`. -/
def Cells (x : Args) (W : List (BitVec 64)) : SepProp :=
  (x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ ((x.S + 832#64) ↦₆₄ (x.ob + BitVec.ofNat 64 (8 * x.OW.length))) ∗
    (x.ob ↦₆₄* W) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW)

open ConLecheX86.Prove.F1.PvFlatL in
/-- The sum of the counts of the types before `i`. -/
def cs (x : Args) (i : Nat) : Nat := psum (cnt x) i

/-- Pair `k` of ORD after the call. -/
def pr (x : Args) (k : Nat) : BitVec 64 × BitVec 64 := ((flatW x).getD k 0#64, BitVec.ofNat 64 ((tix x).getD k 0))

open ConLecheX86.Prove.F1.PvFlatL in
/-- ORD after `k` entries: the first `k` pairs, the rest unchanged. -/
def ordAt (x : Args) (k : Nat) : List (BitVec 64) := pairsAt (pr x) x.OW k

/-! ## The list facts of `pv_flat`'s ghost values -/

section facts
open ConLecheX86.Prove.F1.PvFlatL

theorem ordOut_eq (x : Args) : ordOut x = ordAt x x.c := rfl

theorem cnt_lt (x : Args) (i : Nat) : cnt x i < 2 ^ 64 := (x.IW.getD (x.o + 20 * i + 4) 0#64).isLt

theorem cs_zero (x : Args) : cs x 0 = 0 := psum_zero _

theorem cs_succ (x : Args) (i : Nat) : cs x (i + 1) = cs x i + cnt x i := psum_succ _ _

theorem ordAt_zero (x : Args) : ordAt x 0 = x.OW := pairsAt_zero _ _

theorem ordAt_length (x : Args) {k : Nat} (h : 2 * k ≤ x.OW.length) : (ordAt x k).length = x.OW.length :=
  pairsAt_length _ _ _ h

/-- The pieces' lengths are the counts. -/
def SegOK (x : Args) : Prop := ∀ i, i < x.n → x.ols.getD i 0 + cnt x i ≤ x.LW.length

theorem seg_len {x : Args} (h : SegOK x) :
    ∀ i, i < x.n → ((x.LW.drop (x.ols.getD i 0)).take (cnt x i)).length = cnt x i :=
  fun i hi => length_take_drop _ _ _ (h i hi)

theorem flatW_length {x : Args} (h : SegOK x) : (flatW x).length = cs x x.n :=
  flatMap_range_length _ _ _ (seg_len h)

theorem flatW_getD {x : Args} (h : SegOK x) {i j : Nat} (hi : i < x.n) (hj : j < cnt x i) :
    (flatW x).getD (cs x i + j) 0#64 = x.LW.getD (x.ols.getD i 0 + j) 0#64 := by
  rw [flatW, cs, flatMap_range_getD _ (cnt x) _ x.n i j (seg_len h) hi hj, getD_take_drop _ _ _ _ _ hj]

theorem tix_getD (x : Args) {i j : Nat} (hi : i < x.n) (hj : j < cnt x i) :
    (tix x).getD (cs x i + j) 0 = i := by
  rw [tix, cs, flatMap_range_getD _ (cnt x) _ x.n i j (fun i _ => List.length_replicate) hi hj]
  simp [List.getD_eq_getElem?_getD, hj]

/-- The two stores of entry `k = cs i + j`. -/
theorem ordAt_step {x : Args} (h : SegOK x) {i j : Nat} (hi : i < x.n) (hj : j < cnt x i)
    (hroom : 2 * (cs x i + j) + 2 ≤ x.OW.length) :
    ((ordAt x (cs x i + j)).set (2 * (cs x i + j)) (x.LW.getD (x.ols.getD i 0 + j) 0#64)).set
      (2 * (cs x i + j) + 1) (BitVec.ofNat 64 i) = ordAt x (cs x i + (j + 1)) := by
  have e1 : x.LW.getD (x.ols.getD i 0 + j) 0#64 = (pr x (cs x i + j)).1 := by
    rw [pr, flatW_getD h hi hj]
  have e2 : BitVec.ofNat 64 i = (pr x (cs x i + j)).2 := by
    rw [pr, tix_getD x hi hj]
  rw [e1, e2, ordAt, pairsAt_step _ _ _ hroom, ← Nat.add_assoc]; rfl

theorem ordOut_getD (x : Args) {p : Nat} (hp : p < x.c) : (ordOut x).getD (2 * p) 0#64 = (flatW x).getD p 0#64 :=
  pairsAt_getD (pr x) x.OW 0#64 x.c p hp

/-! ## Machine-word facts -/

theorem lt_of_ult {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

theorem ge_of_ult {u v : BitVec 64} (h : u.ult v = false) : v.toNat ≤ u.toNat := by
  simp [BitVec.ult] at h; omega

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem ofNat_toNat64 (w : BitVec 64) : BitVec.ofNat 64 w.toNat = w := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt w.isLt

/-- `Cells` with the state block at `S` (a register's value). -/
def CellsR (x : Args) (S : BitVec 64) (W : List (BitVec 64)) : SepProp :=
  (x.lr ↦₆₄* x.LR) ∗ ((S + 824#64) ↦₆₄ x.ob) ∗ ((S + 832#64) ↦₆₄ (x.ob + BitVec.ofNat 64 (8 * x.OW.length))) ∗
    (x.ob ↦₆₄* W) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW)

theorem room_toNat (b : BitVec 64) {A B : Nat} (hB : B ≤ A) (hA : A < 2 ^ 64) :
    (b + BitVec.ofNat 64 A - (b + BitVec.ofNat 64 B)).toNat = A - B := by
  have := b.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ptr_inj {b : BitVec 64} {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : b + BitVec.ofNat 64 a = b + BitVec.ofNat 64 c) : a = c := by
  have := congrArg (· - b) h
  simp only [X86WP.bv_add_sub_cancel_left] at this
  exact ofNat_inj ha hc this

end facts

variable [XHost]

def pvFlatC : Contract Args where
  pre x _ := Cells x x.OW
  args x t := ArgsOK x t
  acc x _ := X86WP.RdOK x.lr (8 * x.LR.length) ∧ X86WP.RdOK (x.S + 824#64) 16 ∧
    X86WP.WrOK x.ob (8 * x.OW.length) ∧ X86WP.RdOK x.ib (8 * x.IW.length) ∧
    X86WP.RdOK x.lb (8 * x.LW.length)
  post x _ _ := Cells x (ordOut x)
  res x _ _ := (flatW x).length = x.c ∧ (flatW x).Nodup ∧ 2 * x.c ≤ x.OW.length
  ends _ t a s := GiveUpAt t a s

/-! ## The cut table -/

inductive Cut | entry | type (i : Nat) | ctor (i j : Nat) | outer (p : Nat) | inner (p q : Nat)

/-- What every cut after the entry keeps. -/
def Com (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 x.n ∧
  s.regs.r10.toBitVec = BitVec.ofNat 64 x.c

def TypeRegs (x : Args) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  Com x t s ∧ i ≤ x.n ∧ cs x i ≤ x.c ∧ 2 * cs x i ≤ x.OW.length ∧
  s.regs.rcx.toBitVec = BitVec.ofNat 64 i ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 (cs x i) ∧
  s.regs.r8.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
  s.regs.r11.toBitVec = x.ob + BitVec.ofNat 64 (16 * cs x i) ∧
  X86WP.RdOK s.regs.r8.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
  X86WP.WrOK s.regs.r11.toBitVec (8 * x.OW.length - 16 * cs x i)

def CtorRegs (x : Args) (t : MachineData) (i j : Nat) (s : MachineData) : Prop :=
  Com x t s ∧ i < x.n ∧ j ≤ cnt x i ∧ cs x i + j ≤ x.c ∧ 2 * (cs x i + j) ≤ x.OW.length ∧
  s.regs.rcx.toBitVec = BitVec.ofNat 64 i ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 (cs x i + j) ∧
  s.regs.r8.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
  s.regs.r11.toBitVec = x.ob + BitVec.ofNat 64 (16 * (cs x i + j)) ∧
  s.regs.rsi.toBitVec = x.lb + BitVec.ofNat 64 (8 * (x.ols.getD i 0 + j)) ∧
  s.regs.rdi.toBitVec = BitVec.ofNat 64 (cnt x i - j) ∧
  X86WP.RdOK s.regs.r8.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
  X86WP.WrOK s.regs.r11.toBitVec (8 * x.OW.length - 16 * (cs x i + j)) ∧
  X86WP.RdOK s.regs.rsi.toBitVec (8 * (x.LW.length - (x.ols.getD i 0 + j)))

def OuterRegs (x : Args) (t : MachineData) (p : Nat) (s : MachineData) : Prop :=
  Com x t s ∧ (flatW x).length = x.c ∧ 2 * x.c ≤ x.OW.length ∧ p ≤ x.c ∧
  s.regs.rsi.toBitVec = x.ob + BitVec.ofNat 64 (16 * p) ∧
  s.regs.r11.toBitVec = x.ob + BitVec.ofNat 64 (16 * x.c) ∧
  X86WP.WrOK s.regs.rsi.toBitVec (8 * x.OW.length - 16 * p) ∧
  ∀ p' q, p' < p → p' < q → q < x.c → (flatW x).getD p' 0#64 ≠ (flatW x).getD q 0#64

def InnerRegs (x : Args) (t : MachineData) (p q : Nat) (s : MachineData) : Prop :=
  Com x t s ∧ (flatW x).length = x.c ∧ 2 * x.c ≤ x.OW.length ∧ p < q ∧ q ≤ x.c ∧
  s.regs.rsi.toBitVec = x.ob + BitVec.ofNat 64 (16 * p) ∧
  s.regs.rdi.toBitVec = x.ob + BitVec.ofNat 64 (16 * q) ∧
  s.regs.r11.toBitVec = x.ob + BitVec.ofNat 64 (16 * x.c) ∧
  s.regs.rax.toBitVec = (flatW x).getD p 0#64 ∧
  X86WP.WrOK s.regs.rsi.toBitVec (8 * x.OW.length - 16 * p) ∧
  X86WP.WrOK s.regs.rdi.toBitVec (8 * x.OW.length - 16 * q) ∧
  (∀ p' q', p' < p → p' < q' → q' < x.c → (flatW x).getD p' 0#64 ≠ (flatW x).getD q' 0#64) ∧
  ∀ q', p < q' → q' < q → (flatW x).getD p 0#64 ≠ (flatW x).getD q' 0#64

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pv_flat" | .type _ => "pv_flat__type" | .ctor _ _ => "pv_flat__ctor"
      | .outer _ => "pv_flat__outer" | .inner _ _ => "pv_flat__inner"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pvFlatC.args x s ∧ pvFlatC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .type i => TypeRegs x t i
    | .ctor i j => CtorRegs x t i j
    | .outer p => OuterRegs x t p
    | .inner p q => InnerRegs x t p q
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pvFlatC.pre x t.noMem ∗ R))
    | .type i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (Cells x (ordAt x (cs x i)) ∗ R))
    | .ctor i j => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (Cells x (ordAt x (cs x i + j)) ∗ R))
    | .outer _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (Cells x (ordOut x) ∗ R))
    | .inner _ _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (Cells x (ordOut x) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 130 + (x.n + 1) * 2 ^ 65
    | .type i => fun _ => 2 ^ 130 + (x.n - i) * 2 ^ 65 + 2 ^ 64
    | .ctor i j => fun _ => 2 ^ 130 + (x.n - i) * 2 ^ 65 + (cnt x i - j)
    | .outer p => fun _ => (x.c - p) * 2 ^ 65 + 2 ^ 64
    | .inner p q => fun _ => (x.c - p) * 2 ^ 65 + (x.c - q)

theorem pvFlatC_pre (x : Args) (t : MachineData) : pvFlatC.pre x t = Cells x x.OW := rfl

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvFlatC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrs⟩ := hpre
  obtain ⟨hlr, hS, hLR, h2, h3, h5, hc64, hIW, hIW64, hLW64, hOW64, hols, hty⟩ := hargs
  obtain ⟨alr, aS, aob, aib, alb⟩ := hacc
  rw [pvFlatC_pre]
  simp only [Cells]
  rw [← hlr, ← hS]
  rw [← hlr] at alr
  rw [← hS] at aS
  xrun hk
  xcut (.type 0)
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h3, h5⟩, Nat.zero_le _, by rw [cs_zero]; omega, by rw [cs_zero]; omega,
      rfl, by rw [cs_zero], ?_, ?_, ?_, ?_⟩
    · show x.LR.getD 2 0#64 = _
      rw [h2]; simp
    · show x.ob = _
      rw [cs_zero]; simp
    · show RdOK (x.LR.getD 2 0#64) _
      rw [h2]
      exact aib.sub _ _ (by omega)
    · show WrOK x.ob _
      rw [cs_zero]
      simpa using aob
  · rw [cs_zero, ordAt_zero]
    simp only [Cells]
    rw [← hlr, ← hS]
    exact hm
  · omega

theorem r_type {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : ArgsOK x t) (hacc : pvFlatC.acc x t) (i : Nat) :
    (cuts x R ra t).Region (pvFlatC.Outcome 0 x R ra t) (.type i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hin, hcs, hcs2, hcx, hdx, h8, h11, hr8, hw11⟩ := hpre
  obtain ⟨-, hS, -, -, -, -, hc64, hIW, hIW64, hLW64, hOW64, hols, hty⟩ := hok
  obtain ⟨-, aS, aob, -, alb⟩ := hacc
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact hS
  rw [← h14] at aS
  have hn64 : x.n < 2 ^ 64 := by omega
  have hcs64 : cs x i < 2 ^ 64 := by omega
  xrun hk
  ·
    have hlt0 : s.regs.rcx.toBitVec.ult s.regs.r9.toBitVec = true := by assumption
    rw [hcx, h9] at hlt0
    have hlt : i < x.n := by
      have := lt_of_ult hlt0
      rwa [ofNat_toNat_lt (by omega), ofNat_toNat_lt hn64] at this
    obtain ⟨hp3, hseg⟩ := hty i hlt
    have r3 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ Cells x (ordAt x (cs x i)) ∗ R)
      (a := x.ib) (ws := x.IW) (by simp only [Cells]; xent) (x.o + 20 * i + 3) (by omega) (addr := s.regs.r8.toBitVec + 24#64)
      (by rw [h8, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add,
        show 8 * (x.o + 20 * i) + 24 = 8 * (x.o + 20 * i + 3) by omega])
    have r4 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ Cells x (ordAt x (cs x i)) ∗ R)
      (a := x.ib) (ws := x.IW) (by simp only [Cells]; xent) (x.o + 20 * i + 4) (by omega) (addr := s.regs.r8.toBitVec + 32#64)
      (by rw [h8, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addr_add,
        show 8 * (x.o + 20 * i) + 32 = 8 * (x.o + 20 * i + 4) by omega])
    xrun hk
    xcut (.ctor i 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hlt, Nat.zero_le _, by omega, by omega, hcx, by simpa using hdx,
        h8, by simpa using h11, ?_, ?_, hr8, by simpa using hw11, ?_⟩
      · show x.IW.getD (x.o + 20 * i + 3) 0#64 = _
        rw [hp3]; simp
      · show x.IW.getD (x.o + 20 * i + 4) 0#64 = _
        rw [Nat.sub_zero]; exact (ofNat_toNat64 _).symm
      · show RdOK (x.IW.getD (x.o + 20 * i + 3) 0#64) _
        rw [hp3, Nat.add_zero]
        exact alb.sub _ _ (by omega)
    · simpa using hm
    · have := cnt_lt x i
      omega
  ·
    xend
    exact Or.inr ⟨⟨Or.inr (Or.inl rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    have hge0 : s.regs.rcx.toBitVec.ult s.regs.r9.toBitVec = false := by assumption
    have heq0 : s.regs.rdx.toBitVec = s.regs.r10.toBitVec := by assumption
    rw [hcx, h9] at hge0
    rw [hdx, h10] at heq0
    have hie : i = x.n := by
      have := ge_of_ult hge0
      rw [ofNat_toNat_lt (n := i) (by omega), ofNat_toNat_lt hn64] at this
      omega
    have hcc : cs x i = x.c := ofNat_inj hcs64 hc64 heq0
    subst hie
    simp only [Cells]
    rw [← h14]
    xrun hk
    xcut (.outer 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, by rw [flatW_length (fun i hi => (hty i hi).2), hcc],
        by omega, Nat.zero_le _, by simp, by rw [h11, hcc], by simpa using aob, fun p' _ hp' => absurd hp' (by omega)⟩
    · rw [ordOut_eq, ← hcc]
      simp only [Cells]
      rw [← h14]
      exact hm
    · omega

theorem r_ctor {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : ArgsOK x t) (hacc : pvFlatC.acc x t) (i j : Nat) :
    (cuts x R ra t).Region (pvFlatC.Outcome 0 x R ra t) (.ctor i j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hlt, hj, hk1, hk2, hcx, hdx, h8, h11, hsi, hdi, hr8, hw11,
    hrsi⟩ := hpre
  obtain ⟨-, hS, -, -, -, -, hc64, hIW, hIW64, hLW64, hOW64, hols, hty⟩ := hok
  obtain ⟨-, aS, aob, -, alb⟩ := hacc
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact hS
  rw [← h14] at aS
  have hn64 : x.n < 2 ^ 64 := by omega
  have hseg := (hty i hlt).2
  have hcnt := cnt_lt x i
  simp only [Cells]
  rw [← h14]
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨Or.inr (Or.inl rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    xend
    exact Or.inr ⟨⟨Or.inr (Or.inr rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    have hnz : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have hkc0 : s.regs.rdx.toBitVec.ult s.regs.r10.toBitVec = true := by assumption
    have hroom0 : BitVec.ult (x.ob + BitVec.ofNat 64 (8 * x.OW.length) - s.regs.r11.toBitVec) 16#64 = false := by
      assumption
    rw [hdi] at hnz
    rw [hdx, h10] at hkc0
    rw [h11] at hroom0
    have hjlt : j < cnt x i := by have := bne_zero_of (by omega) hnz; omega
    have hkc : cs x i + j < x.c := by
      have := lt_of_ult hkc0
      rwa [ofNat_toNat_lt (n := cs x i + j) (by omega), ofNat_toNat_lt hc64] at this
    have hroom : 2 * (cs x i + j) + 2 ≤ x.OW.length := by
      have := ge_of_ult hroom0
      rw [room_toNat _ (by omega) (by omega)] at this
      simp at this
      omega
    have h11n : s.regs.r11.toBitVec.toNat = x.ob.toNat + 16 * (cs x i + j) := by
      rw [h11, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlen : (ordAt x (cs x i + j)).length = x.OW.length := ordAt_length x (by omega)
    have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
        CellsR x s.regs.r14.toBitVec (ordAt x (cs x i + j)) ∗ R)
      (a := x.lb) (ws := x.LW) (by simp only [CellsR]; xent) (x.ols.getD i 0 + j) (by omega) hsi
    xrun hk
    have idx0 : (s.regs.r11.toBitVec - x.ob).toNat / 8 = 2 * (cs x i + j) := by
      rw [h11, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    have idx1 : (s.regs.r11.toBitVec + 8#64 - x.ob).toNat / 8 = 2 * (cs x i + j) + 1 := by
      rw [h11, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, X86WP.bv_add_sub_cancel_left,
        BitVec.toNat_ofNat]; omega
    xcut (.ctor i (j + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hlt, by omega, by omega, by omega, hcx, ?_, h8, ?_, ?_, ?_,
        hr8, ?_, ?_⟩
      · show s.regs.rdx.toBitVec + 1#64 = _
        rw [hdx, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat, Nat.add_assoc]
      · show s.regs.r11.toBitVec + 16#64 = _
        rw [h11, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
        congr 2 <;> omega
      · show s.regs.rsi.toBitVec + 8#64 = _
        rw [hsi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
        congr 2 <;> omega
      · show s.regs.rdi.toBitVec - 1#64 = _
        rw [hdi, sub_one_ofNat (by omega) (by omega)]
        congr 1 <;> omega
      · exact hw11.within (by
          rw [X86WP.bv_add_sub_cancel_left, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega)
      · exact hrsi.within (by
          rw [X86WP.bv_add_sub_cancel_left, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega)
    · rw [idx0, idx1, hcx, ordAt_step (fun i hi => (hty i hi).2) hlt hjlt hroom] at hm
      simp only [Cells]
      rw [← h14]
      xsep hm
    · omega
  ·
    have hz : s.regs.rdi.toBitVec = 0#64 := by assumption
    rw [hdi] at hz
    have hje : j = cnt x i := by have := eq_zero_of (by omega) hz; omega
    subst hje
    xcut (.type (i + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, by omega, by rw [cs_succ]; omega, by rw [cs_succ]; omega,
        ?_, by rw [cs_succ]; exact hdx, ?_, by rw [cs_succ]; exact h11, ?_, by rw [cs_succ]; exact hw11⟩
      · show s.regs.rcx.toBitVec + 1#64 = _
        rw [hcx, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
      · show s.regs.r8.toBitVec + 160#64 = _
        rw [h8, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, addr_add]
        congr 2 <;> omega
      · exact hr8.within (by
          rw [X86WP.bv_add_sub_cancel_left, show (160#64 : BitVec 64).toNat = 160 from rfl]; omega)
    · rw [cs_succ]
      simp only [Cells]
      rw [← h14]
      exact hm
    · omega

/-- A return of `pv_flat`: what the contract's outcome asks, from the result and the memory. -/
theorem flat_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (flatW x).length = x.c ∧ (flatW x).Nodup ∧ 2 * x.c ≤ x.OW.length)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Cells x (ordOut x) ∗ R)) :
    pvFlatC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by omega) (ret_mem0 hm)⟩, hkept, hres⟩

theorem r_outer {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : ArgsOK x t) (p : Nat) :
    (cuts x R ra t).Region (pvFlatC.Outcome 0 x R ra t) (.outer p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hfl, hc2, hp, hsi, h11, hwsi, hdone⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hc64, -, -, -, hOW64, -, -⟩ := hok
  have hc16 : 16 * x.c < 2 ^ 64 := by omega
  xrun hk
  ·
    have hne : (s.regs.rsi.toBitVec == s.regs.r11.toBitVec) = false := by assumption
    have hpc : p < x.c := by
      rcases Nat.lt_or_ge p x.c with h | h
      · exact h
      · exfalso
        have e : p = x.c := by omega
        subst e
        rw [hsi, h11] at hne
        simp at hne
    have hlen : (ordOut x).length = x.OW.length := ordAt_length x hc2
    have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ Cells x (ordOut x) ∗ R)
      (a := x.ob) (ws := ordOut x) (by simp only [Cells]; xent) (2 * p) (by omega)
      (addr := s.regs.rsi.toBitVec) (by rw [hsi]; congr 2 <;> omega)
    xrun hk
    xcut (.inner p (p + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hfl, hc2, by omega, by omega, hsi, ?_, h11, ?_, hwsi, ?_,
        hdone, fun q' h1 h2 => absurd h2 (by omega)⟩
      · show s.regs.rsi.toBitVec + 16#64 = _
        rw [hsi, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
        congr 2 <;> omega
      · show (ordOut x).getD (2 * p) 0#64 = _
        exact ordOut_getD x hpc
      · exact hwsi.within (by
          rw [X86WP.bv_add_sub_cancel_left, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega)
    · exact hm
    · omega
  ·
    have heq : s.regs.rsi.toBitVec = s.regs.r11.toBitVec := by assumption
    rw [hsi, h11] at heq
    have hpc : p = x.c := by have := ptr_inj (by omega) (by omega) heq; omega
    xend
    refine flat_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨hfl, ?_, hc2⟩
      (by rw [← hsp]; exact hm)
    apply ConLecheX86.Prove.F1.PvFlatL.nodup_of_getD _ 0#64
    intro p' q hpq hq
    exact hdone p' q (by omega) hpq (by omega)

theorem r_inner {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : ArgsOK x t) (p q : Nat) :
    (cuts x R ra t).Region (pvFlatC.Outcome 0 x R ra t) (.inner p q) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hfl, hc2, hpq, hq, hsi, hdi, h11, hax, hwsi, hwdi, hdone,
    hrow⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hc64, -, -, -, hOW64, -, -⟩ := hok
  have hc16 : 16 * x.c < 2 ^ 64 := by omega
  xrun hk
  ·
    have hne : (s.regs.rdi.toBitVec == s.regs.r11.toBitVec) = false := by assumption
    have hqc : q < x.c := by
      rcases Nat.lt_or_ge q x.c with h | h
      · exact h
      · exfalso
        have e : q = x.c := by omega
        subst e
        rw [hdi, h11] at hne
        simp at hne
    have hlen : (ordOut x).length = x.OW.length := ordAt_length x hc2
    have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ Cells x (ordOut x) ∗ R)
      (a := x.ob) (ws := ordOut x) (by simp only [Cells]; xent) (2 * q) (by omega)
      (addr := s.regs.rdi.toBitVec) (by rw [hdi]; congr 2 <;> omega)
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨Or.inr (Or.inl rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
    ·
      have hdiff : (s.regs.rax.toBitVec == (ordOut x).getD (2 * q) 0#64) = false := by assumption
      rw [hax, ordOut_getD x hqc] at hdiff
      have hpq' : (flatW x).getD p 0#64 ≠ (flatW x).getD q 0#64 := by
        intro e; rw [e] at hdiff; simp at hdiff
      xcut (.inner p (q + 1))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hfl, hc2, by omega, by omega, hsi, ?_, h11, hax, hwsi, ?_,
          hdone, ?_⟩
        · show s.regs.rdi.toBitVec + 16#64 = _
          rw [hdi, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
          congr 2 <;> omega
        · exact hwdi.within (by
            rw [X86WP.bv_add_sub_cancel_left, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega)
        · intro q' h1 h2
          rcases Nat.lt_or_ge q' q with h | h
          · exact hrow q' h1 h
          · have e : q' = q := by omega
            subst e
            exact hpq'
      · exact hm
      · omega
  ·
    have heq : s.regs.rdi.toBitVec = s.regs.r11.toBitVec := by assumption
    rw [hdi, h11] at heq
    have hqc : q = x.c := by have := ptr_inj (by omega) (by omega) heq; omega
    xcut (.outer (p + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrs, h9, h10⟩, hfl, hc2, by omega, ?_, h11, ?_, ?_⟩
      · show s.regs.rsi.toBitVec + 16#64 = _
        rw [hsi, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
        congr 2 <;> omega
      · exact hwsi.within (by
          rw [X86WP.bv_add_sub_cancel_left, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega)
      · intro p' q' h1 h2 h3
        rcases Nat.lt_or_ge p' p with h | h
        · exact hdone p' q' h h2 h3
        · have e : p' = p := by omega
          subst e
          exact hrow q' h2 (by omega)
    · exact hm
    · omega

/-- **`pv_flat` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pvFlat_meets_code {k : Nat} (hk : XInfixAt code k) :
    pvFlatC.Meets 0 (Kraken.Labels.label! "pv_flat") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .type i => r_type hk x R ra t hargs hacc i
         | .ctor i j => r_ctor hk x R ra t hargs hacc i j
         | .outer p => r_outer hk x R ra t hargs p
         | .inner p q => r_inner hk x R ra t hargs p q)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`pv_flat`, the pinned text**, placed anywhere in any host program. -/
theorem pv_flat_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_flat k) :
    pvFlatC.Meets 0 (Kraken.Labels.label! "pv_flat") :=
  pvFlat_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvFlat
