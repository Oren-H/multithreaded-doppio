import ConLecheX86.F2.Prove.Lvl.Nf.Words
import ConLecheX86.F2.Prove.Lvl.Nf.Call
import ConLecheX86.F2.Prove.Lvl.ZwwGoC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-! ## The pool -/

/-- The address of piece `i`. -/
def At (P : BitVec 64) (i : Nat) : BitVec 64 := P + BitVec.ofNat 64 (40 * i)

/-- The pool's array: 5,200 pieces, writable, not at address 0. -/
structure PoolOK [XHost] (P : BitVec 64) (W : List (BitVec 64)) : Prop where
  len : W.length = 26000
  pos : 0 < P.toNat
  top : P.toNat + 208000 < 2 ^ 64
  wr : WrOK P 208000

/-- Below word `n` nothing has changed. -/
def SameBelow (n : Nat) (W W' : List (BitVec 64)) : Prop := W'.length = W.length ∧ ∀ j, j < n → W'.getD j 0#64 = W.getD j 0#64

theorem At_toNat {P : BitVec 64} {i : Nat} (hP : P.toNat + 208000 < 2 ^ 64) (hi : i ≤ 5200) : (At P i).toNat = P.toNat + 40 * i := by
  unfold At; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem At_inj {P : BitVec 64} {i j : Nat} (hP : P.toNat + 208000 < 2 ^ 64) (hi : i ≤ 5200) (hj : j ≤ 5200) : At P i = At P j ↔ i = j := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [At_toNat hP hi, At_toNat hP hj] at this; omega
  · rintro rfl; rfl

theorem At_succ (P : BitVec 64) (i : Nat) : At P i + 40#64 = At P (i + 1) := by
  unfold At; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem At_ne_zero {P : BitVec 64} {i : Nat} (h0 : 0 < P.toNat) (hP : P.toNat + 208000 < 2 ^ 64) (hi : i ≤ 5200) : At P i ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [At_toNat hP hi, BitVec.toNat_ofNat] at this; omega

/-! ## The lists' routines -/

variable [XHost]

/-- What `lvl_nf_ins` is given: the pool, the list's first place and length, the comparisons left. The piece stands behind the list. -/
structure InsA where
  P : BitVec 64
  W : List (BitVec 64)
  s : Nat
  n : Nat
  b : Nat

/-- **`lvl_nf_ins`.** -/
def insC : Proc InsA (List (BitVec 64)) where
  need _ := 8
  mem x := x.P ↦₆₄* x.W
  args x t := PoolOK x.P x.W ∧ t.regs.rdi.toBitVec = At x.P x.s ∧ t.regs.rsi.toBitVec = At x.P (x.s + x.n) ∧ x.s + x.n < 5200 ∧ t.regs.r13.toBitVec.toNat = x.b
  res x W' t s := s.regs.r12 = t.regs.r12 ∧ SameBelow (5 * x.s) x.W W' ∧ match ins (pcs x.W x.s x.n) (pcAt x.W (x.s + x.n)) x.b with
    | none => s.regs.rax.toBitVec = 0#64
    | some (M, b') => s.regs.rax.toBitVec = At x.P (x.s + M.length) ∧ s.regs.r13.toBitVec.toNat = b' ∧ M.length ≤ x.n + 1 ∧ pcs W' x.s M.length = M
  out x W' := x.P ↦₆₄* W'

/-- What `lvl_nf_below` is given: two stretches of the pool. -/
structure BelowA where
  P : BitVec 64
  W : List (BitVec 64)
  f : Nat
  n : Nat
  g : Nat
  m : Nat
  b : Nat

/-- **`lvl_nf_below`.** -/
def belowC : Proc BelowA Unit where
  need _ := 8
  mem x := x.P ↦₆₄* x.W
  args x t := PoolOK x.P x.W ∧ t.regs.rdi.toBitVec = At x.P x.f ∧ t.regs.rsi.toBitVec = At x.P (x.f + x.n) ∧ t.regs.rdx.toBitVec = At x.P x.g ∧
    t.regs.rcx.toBitVec = At x.P (x.g + x.m) ∧ x.f + x.n ≤ 5200 ∧ x.g + x.m ≤ 5200 ∧ t.regs.r13.toBitVec.toNat = x.b
  res x _ t s := s.regs.r12 = t.regs.r12 ∧ match belowL (pcs x.W x.g x.m) (pcs x.W x.f x.n) x.b with
    | none => s.regs.rax.toBitVec = 0#64
    | some (y, b') => s.regs.rax.toBitVec = BitVec.ofNat 64 (1 + y.toNat) ∧ s.regs.r13.toBitVec.toNat = b'
  out x _ := x.P ↦₆₄* x.W

/-- The set that `lvl_nf_add` joins: the frame's zero words, or a piece's. -/
def setPc (W : List (BitVec 64)) : Option Nat → Piece
  | none => Piece.num 0
  | some i => pcAt W i

/-- Where it stands. -/
def setAt (F : BitVec 64) : Option Nat → BitVec 64
  | none => F
  | some i => At (F + 33096#64) i

/-- What `lvl_nf_add` is given: the frame, the pool, the list's first place and length, the pieces from `f` to `e`, the set, the comparisons left. -/
structure AddA where
  F : BitVec 64
  W : List (BitVec 64)
  s : Nat
  n : Nat
  f : Nat
  e : Nat
  c : Option Nat
  b : Nat

/-- The words of the frame that `lvl_nf_add` reads. -/
def Limits (F : BitVec 64) : SepProp := (F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ ((F + 304#64) ↦₆₄ (F + 241056#64))

/-- The frame's access. -/
structure FrameOK (F : BitVec 64) : Prop where
  top : F.toNat + 241096 < 2 ^ 64
  wr : WrOK F 241096

/-- **`lvl_nf_add`.** -/
def addC : Proc AddA (List (BitVec 64)) where
  need _ := 56
  mem x := Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* x.W)
  args x t := FrameOK x.F ∧ x.W.length = 26000 ∧ t.regs.rbp.toBitVec = x.F ∧ t.regs.rdi.toBitVec = At (x.F + 33096#64) x.s ∧
    t.regs.rsi.toBitVec = At (x.F + 33096#64) (x.s + x.n) ∧ t.regs.rdx.toBitVec = At (x.F + 33096#64) x.f ∧ t.regs.rcx.toBitVec = At (x.F + 33096#64) x.e ∧
    t.regs.r8.toBitVec = setAt x.F x.c ∧ x.s + x.n ≤ 5200 ∧ x.f ≤ x.e ∧ x.e ≤ x.s ∧ (∀ i, x.c = some i → i < x.s) ∧ t.regs.r13.toBitVec.toNat = x.b
  res x W' t s := s.regs.r12 = t.regs.r12 ∧ SameBelow (5 * x.s) x.W W' ∧ match addL x.s (setPc x.W x.c) (pcs x.W x.s x.n) (pcs x.W x.f (x.e - x.f)) x.b with
    | none => s.regs.rax.toBitVec = 0#64
    | some (M, b') => s.regs.rax.toBitVec = At (x.F + 33096#64) (x.s + M.length) ∧ s.regs.r13.toBitVec.toNat = b' ∧ x.s + M.length < 5200 ∧ pcs W' x.s M.length = M
  out x W' := Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W')

/-! ## The table of the kept lists -/

/-- Place `i` is taken. -/
def taken (bits : List (BitVec 64)) (i : Nat) : Bool := (bits.getD (i / 64) 0#64).getLsbD (i % 64)

/-- Where the search for a handle begins. -/
def home (h : Nat) : Nat := ((BitVec.ofNat 64 h * 11400714819323198485#64) >>> 53).toNat

/-- Entry `i` of the table holds the level's list. -/
def EntAt (st : Store) (tab : List (BitVec 32)) (i : Nat) (q : Level × Nat × Nat) : Prop :=
  st.decodeL (tab.getD (4 * i) 0#32).toNat = some q.1 ∧ (tab.getD (4 * i + 2) 0#32).toNat = 33096 + 40 * q.2.1 ∧ (tab.getD (4 * i + 3) 0#32).toNat = 33096 + 40 * q.2.2 ∧
    q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ 5200

/-- **The table stands for the kept lists**: `sl` are their places, the last one kept first. From a handle's home to its place every place is taken. -/
structure TabOK (st : Store) (bits : List (BitVec 64)) (tab : List (BitVec 32)) (memo : List (Level × Nat × Nat)) : Prop where
  blen : bits.length = 32
  tlen : tab.length = 8192
  most : memo.length ≤ 1000
  keys : (memo.map (·.1)).Nodup
  slots : ∃ sl : List Nat, sl.Nodup ∧ (∀ i, i < 2048 → (taken bits i = true ↔ i ∈ sl)) ∧ (∀ i ∈ sl, i < 2048) ∧ sl.length = memo.length ∧ (∀ p ∈ sl.zip memo, EntAt st tab p.1 p.2) ∧
    ∀ i ∈ sl, ∃ d, i = (home (tab.getD (4 * i) 0#32).toNat + d) % 2048 ∧ d < 2048 ∧ ∀ j, j < d → taken bits ((home (tab.getD (4 * i) 0#32).toNat + j) % 2048) = true

/-- The look-up. -/
def look (memo : List (Level × Nat × Nat)) (l : Level) : Option (Nat × Nat) := (memo.find? fun q => q.1 == l).map (·.2)

/-- The memory of a look-up. -/
def Tab (F : BitVec 64) (bits : List (BitVec 64)) (tab : List (BitVec 32)) : SepProp := ((F + 32#64) ↦₆₄* bits) ∗ X86WP.Heap.pointsToWords32 (F + 328#64) tab

/-- What a look-up is given: the frame, the store, the table, the handle and its level. -/
structure GetA where
  F : BitVec 64
  st : Store
  bits : List (BitVec 64)
  tab : List (BitVec 32)
  memo : List (Level × Nat × Nat)
  h : Nat
  l : Level

/-- The registers' part of a look-up's answer. -/
def Found (F : BitVec 64) (r : Option (Nat × Nat)) (s : MachineData) : Prop := match r with
  | none => s.regs.rax.toBitVec = 0#64
  | some (f, e) => s.regs.rax.toBitVec = At (F + 33096#64) f ∧ s.regs.rdx.toBitVec = At (F + 33096#64) e

/-- **`lvl_nf_get`**: it reads only. -/
def getC : Proc GetA Unit where
  need _ := 0
  mem x := Tab x.F x.bits x.tab
  args x t := FrameOK x.F ∧ t.regs.rbp.toBitVec = x.F ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.st.WF2 ∧ x.st.decodeL x.h = some x.l ∧ TabOK x.st x.bits x.tab x.memo
  res x _ t s := s.regs.rdi = t.regs.rdi ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ Found x.F (look x.memo x.l) s
  out x _ := Tab x.F x.bits x.tab

/-! ## The store's levels -/

/-- The arena: its address, the store, its units. -/
structure Ar where
  B : BitVec 64
  st : Store
  us : List (BitVec 32)

/-- What the code may read there. -/
structure ArOK (a : Ar) : Prop where
  wf : a.st.WF2
  ar : ArenaOK2 a.st a.us
  rd : RdOK a.B (4 * a.us.length)

/-- What `lvl_nf_have` is given: a look-up and the arena, the place of `r12`. -/
structure HaveA extends GetA where
  B : BitVec 64
  us : List (BitVec 32)
  p : Nat

/-- **`lvl_nf_have`**: 0 has the empty list at the first free place. -/
def haveC : Proc HaveA Unit where
  need _ := 0
  mem x := X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F x.bits x.tab
  args x t := getC.args x.toGetA t ∧ ArOK ⟨x.B, x.st, x.us⟩ ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.r12.toBitVec = At (x.F + 33096#64) x.p
  res x _ t s := s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ Found x.F (if x.l = .zero then some (x.p, x.p) else look x.memo x.l) s
  out x _ := X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F x.bits x.tab

/-- What `lvl_nf_side` is given: the arena, a max. -/
structure SideA extends Ar where
  h : Nat
  a : Level
  c : Level

/-- **`lvl_nf_side`**: the handles of the two sides as `side` orders them. -/
def sideC : Proc SideA Unit where
  need _ := 0
  mem x := X86WP.Heap.pointsToWords32 x.B x.us
  args x t := ArOK x.toAr ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.st.decodeL x.h = some (.max x.a x.c)
  res x _ t s := s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ x.st.decodeL s.regs.rax.toBitVec.toNat = some (side x.a x.c).1 ∧
    x.st.decodeL s.regs.rdx.toBitVec.toNat = some (side x.a x.c).2
  out x _ := X86WP.Heap.pointsToWords32 x.B x.us

/-- The frame's changing parts. -/
structure Fr where
  bits : List (BitVec 64)
  left : BitVec 32
  dep : BitVec 32
  np : BitVec 32
  tab : List (BitVec 32)
  W : List (BitVec 64)

/-- The frame in memory, without the caller's own cells at 300, 312 and 320. -/
def FrM (F : BitVec 64) (f : Fr) : SepProp :=
  Limits F ∗ Tab F f.bits f.tab ∗ ((F + 288#64) ↦₃₂ f.left) ∗ ((F + 292#64) ↦₃₂ f.dep) ∗ ((F + 296#64) ↦₃₂ f.np) ∗ ((F + 33096#64) ↦₆₄* f.W)

/-- **The frame stands for a state**: `d` levels of nesting are left. -/
structure StOK (st : Store) (f : Fr) (d : Nat) (σ : St) : Prop where
  tab : TabOK st f.bits f.tab σ.memo
  sum : σ.memo.length + σ.left = 1000
  left : f.left.toNat = σ.left
  dep : f.dep.toNat = d
  np : f.np.toNat = σ.par.length
  par : σ.par.length ≤ 256
  wlen : f.W.length = 26000
  pool : σ.pool = pcs f.W 0 σ.pool.length
  room : σ.pool.length ≤ 5200
  mem : ∀ q ∈ σ.memo, q.2.2 ≤ σ.pool.length

/-- The bytes that `lvl_nf_go` needs below its return cell, with `d` levels of nesting left. -/
def goNeed (d : Nat) : Nat := 80 * d + 64

end ConLecheX86.F2.Prove.Lvl.Nf
