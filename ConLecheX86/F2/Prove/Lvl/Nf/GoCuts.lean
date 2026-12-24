import ConLecheX86.F2.Prove.Lvl.Nf.Frame
import ConLecheX86.F2.Prove.Lvl.Nf.Code
import ConLecheX86.Level.NfGoEq

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

/-! ## The contract -/

/-- What `lvl_nf_go` is given: the arena, the frame, the levels of nesting left, the state, a handle and its level. -/
structure GoA extends Ar where
  F : BitVec 64
  f : Fr
  d : Nat
  σ : St
  h : Nat
  l : Level

/-- The lengths of the frame's lists. -/
structure FrLen (f : Fr) : Prop where
  bits : f.bits.length = 32
  tab : f.tab.length = 8192
  W : f.W.length = 26000

omit [XHost] in
theorem StOK.lens {st : Store} {f : Fr} {d : Nat} {σ : St} (h : StOK st f d σ) : FrLen f := ⟨h.tab.blen, h.tab.tlen, h.wlen⟩

/-- The registers and the frame at the return, for the function's answer. -/
def GoRes (x : GoA) (f' : Fr) (s : MachineData) : GoAns → Prop
  | none => s.regs.rax.toBitVec = 0#64
  | some (r, σ') => Found x.F (some r) s ∧ s.regs.r12.toBitVec = At (x.F + 33096#64) σ'.pool.length ∧ s.regs.r13.toBitVec.toNat = σ'.b ∧ StOK x.st f' x.d σ'

/-- **`lvl_nf_go`.** -/
def goC : Proc GoA Fr where
  need x := goNeed x.d
  mem x := X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F x.f
  args x t := FrameOK x.F ∧ ArOK x.toAr ∧ t.regs.rbp.toBitVec = x.F ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.st.decodeL x.h = some x.l ∧
    t.regs.r12.toBitVec = At (x.F + 33096#64) x.σ.pool.length ∧ t.regs.r13.toBitVec.toNat = x.σ.b ∧ StOK x.st x.f x.d x.σ ∧ Ok x.σ
  res x f' _ s := FrLen f' ∧ GoRes x f' s (go x.d x.l x.σ)
  out x f' := X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F f'

/-- The contract at `n` levels of nesting left. -/
def goAt (n : Nat) : Proc GoA Fr := { goC with args := fun x t => goC.args x t ∧ x.d = n }

/-! ## The body -/

/-- What a call gives that comes to the body with `d` levels left for its sides. -/
structure Env (x : GoA) (d : Nat) (lo : BitVec 64) (t : MachineData) : Prop where
  fr : FrameOK x.F
  ar : ArOK x.toAr
  rbp : t.regs.rbp.toBitVec = x.F
  r15 : t.regs.r15.toBitVec = x.B
  dl : x.st.decodeL x.h = some x.l
  hd : x.d = d + 1
  area : StackArea lo t.regs.rsp.toBitVec
  room : lo.toNat + (80 * d + 144) ≤ t.regs.rsp.toBitVec.toNat
  top : t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64
  dlt : d + 1 < 2 ^ 32

/-- The base of the 64 bytes of locals. -/
def bas (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 72#64

omit [XHost] in
theorem bas_toNat {t : MachineData} {lo : BitVec 64} {d : Nat} (h : lo.toNat + (80 * d + 144) ≤ t.regs.rsp.toBitVec.toNat) : (bas t).toNat + 72 = t.regs.rsp.toBitVec.toNat := by
  unfold bas; have := t.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The registers that hold at every cut of the body. -/
structure Regs (x : GoA) (t s : MachineData) : Prop where
  sp : s.regs.rsp.toBitVec = bas t
  rbp : s.regs.rbp = t.regs.rbp
  r15 : s.regs.r15 = t.regs.r15
  r14 : s.regs.r14 = t.regs.r14
  df : s.df = false

/-- **The registers and the state at a cut of the body**: the frame `f` stands for `σ`, the first free piece is `p`, `b` comparisons are left, the level has no list yet. -/
structure Live (x : GoA) (d : Nat) (t : MachineData) (f : Fr) (σ : St) (p b : Nat) (s : MachineData) : Prop extends Regs x t s where
  rbx : s.regs.rbx.toBitVec.toNat = x.h
  r12 : s.regs.r12.toBitVec = At (x.F + 33096#64) p
  r13 : s.regs.r13.toBitVec.toNat = b
  ble : b ≤ 4194304
  st : StOK x.st f d σ
  ok : Ok σ
  new : σ.get x.l = none

/-- **The memory of the body**: the return cell and `rbx`, the locals `L`, the stack area below, the arena, the frame. -/
def BM (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (L : SepProp) (f : Fr) : SepProp :=
  ((bas t + 72#64) ↦₆₄ ra.toBitVec) ∗ ((bas t + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ L ∗ memRegion lo ((bas t).toNat - lo.toNat) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F f ∗ R

/-- The locals, nothing said. -/
def anyL (r : BitVec 64) : SepProp := memRegion r 64

def fstL (r : BitVec 64) (v : BitVec 32) : SepProp := (r ↦₃₂ v) ∗ memRegion (r + 4#64) 60

def sndL (r : BitVec 64) (v : BitVec 32) (e : BitVec 64) : SepProp := (r ↦₃₂ v) ∗ memRegion (r + 4#64) 4 ∗ ((r + 8#64) ↦₆₄ e) ∗ memRegion (r + 16#64) 48

/-- The locals of an `imax`: the right side's list, the left side's, the end of the conditions, the cursor, the result's first piece. -/
def imL (r : BitVec 64) (c0 c1 a0 a1 de cu re : BitVec 64) : SepProp :=
  (r ↦₆₄ c0) ∗ ((r + 8#64) ↦₆₄ c1) ∗ ((r + 16#64) ↦₆₄ a0) ∗ ((r + 24#64) ↦₆₄ a1) ∗ ((r + 32#64) ↦₆₄ de) ∗ ((r + 40#64) ↦₆₄ cu) ∗ ((r + 48#64) ↦₆₄ re) ∗ memRegion (r + 56#64) 8

/-! ## The cut table -/

/-- The two lists of an `imax`, both in the pool: the right side's has a piece. -/
structure Two (σ : St) (rc ra : Nat × Nat) : Prop where
  c : rc.1 < rc.2
  cin : rc.2 ≤ σ.pool.length
  a : ra.1 ≤ ra.2
  ain : ra.2 ≤ σ.pool.length

inductive Cut
  | entry
  /-- `i` pieces of the side's list `r` stand, one more each, from the first free place on -/
  | sCopy (f : Fr) (σ : St) (r : Nat × Nat) (i : Nat)
  /-- the spine's node `max a c`, in the locals the handle `v`: its parts have no lists yet -/
  | mFirst (f : Fr) (σ : St) (v : BitVec 32) (a c : Level)
  /-- the spine's node `max a c`: `acc` is gathered -/
  | mSecond (f : Fr) (σ : St) (v : BitVec 32) (a c : Level) (acc : List Piece) (b : Nat)
  /-- `acc` are the conditions of the first `j` pieces of the right side's list -/
  | iCond (f : Fr) (σ : St) (rc ra : Nat × Nat) (acc : List Piece) (j b : Nat) (re : BitVec 64)
  /-- `j` pieces of the right side's list stand behind the conditions `D` -/
  | iCopy (f : Fr) (σ : St) (rc ra : Nat × Nat) (D : List Piece) (j b : Nat) (cu : BitVec 64)
  /-- `m` conditions are done, `acc` stands behind the conditions -/
  | iEach (f : Fr) (σ : St) (rc ra : Nat × Nat) (D acc : List Piece) (m b : Nat)
  /-- the list `r` is to be kept -/
  | keep (f : Fr) (σ : St) (r : Nat × Nat)
  /-- `e` places from the handle's home on are taken -/
  | probe (f : Fr) (σ : St) (r : Nat × Nat) (n e : Nat)
  /-- there is no form -/
  | fail (f : Fr)
  /-- the level is the parameter `y` -/
  | param (f : Fr) (y : Name)
  /-- the level is `imax a c` -/
  | imax (f : Fr) (a c : Level)
  /-- the look-up has said that the level has no list -/
  | make

/-- What holds behind a look-up that finds nothing: the registers of the call, all but the look-up's own. -/
structure Mk (x : GoA) (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rdi : s.regs.rdi = t.regs.rdi
  df : s.df = false
  nz : x.l ≠ .zero
  new : x.σ.get x.l = none

/-- What holds of registers and state at a cut. -/
def cutPre (x : GoA) (d : Nat) (t : MachineData) : Cut → MachineData → Prop
  | .entry, s => s.regs = t.regs ∧ s.df = false
  | .sCopy f σ r i, s => Live x d t f σ σ.pool.length σ.b s ∧ r.1 ≤ r.2 ∧ r.2 ≤ σ.pool.length ∧ i ≤ r.2 - r.1 ∧ σ.pool.length + i ≤ 5200 ∧
      s.regs.rax.toBitVec = At (x.F + 33096#64) (r.1 + i) ∧ s.regs.rdx.toBitVec = At (x.F + 33096#64) r.2 ∧ s.regs.rcx.toBitVec = At (x.F + 33096#64) (σ.pool.length + i) ∧
      s.regs.r9.toBitVec = 4294967296#64 ∧ pcs f.W σ.pool.length i = (pcs f.W r.1 i).map Piece.up ∧ go x.d x.l x.σ = kSucc x.l (some (r, σ))
  | .mFirst f σ v a c, s => Live x d t f σ σ.pool.length σ.b s ∧ x.st.decodeL v.toNat = some (.max a c) ∧ sizeOf (Level.max a c) ≤ sizeOf x.l ∧ isMax x.l = true ∧
      go x.d x.l x.σ = kMax x.l (first (go d) (.max a c) σ)
  | .mSecond f σ v a c acc b, s => Live x d t f σ σ.pool.length b s ∧ x.st.decodeL v.toNat = some (.max a c) ∧ sizeOf (Level.max a c) ≤ sizeOf x.l ∧
      σ.pool.length + acc.length ≤ 5200 ∧ pcs f.W σ.pool.length acc.length = acc ∧ go x.d x.l x.σ = kGather x.l σ (second σ (.max a c) acc b)
  | .iCond f σ rc ra acc j b _, s => Live x d t f σ σ.pool.length b s ∧ Two σ rc ra ∧ rc.1 + j ≤ rc.2 ∧ (acc ≠ [] ∨ rc.1 + j < rc.2) ∧
      σ.pool.length + acc.length ≤ 5200 ∧ pcs f.W σ.pool.length acc.length = acc ∧ go x.d x.l x.σ = kConds x.l rc ra σ (conds σ.pool.length acc (σ.slice (rc.1 + j) rc.2) b)
  | .iCopy f σ rc ra D j b _, s => Live x d t f σ σ.pool.length b s ∧ Two σ rc ra ∧ rc.1 + j ≤ rc.2 ∧ D ≠ [] ∧ σ.pool.length + D.length + j ≤ 5200 ∧
      s.regs.rax.toBitVec = At (x.F + 33096#64) (rc.1 + j) ∧ s.regs.rcx.toBitVec = At (x.F + 33096#64) (σ.pool.length + D.length + j) ∧
      pcs f.W σ.pool.length D.length = D ∧ pcs f.W (σ.pool.length + D.length) j = pcs f.W rc.1 j ∧ go x.d x.l x.σ = kConds x.l rc ra σ (some (D, b))
  | .iEach f σ rc ra D acc m b, s => Live x d t f σ (σ.pool.length + m) b s ∧ Two σ rc ra ∧ m < D.length ∧ σ.pool.length + D.length + acc.length < 5200 ∧
      pcs f.W σ.pool.length D.length = D ∧ pcs f.W (σ.pool.length + D.length) acc.length = acc ∧
      go x.d x.l x.σ = kEach x.l σ D (each (σ.pool.length + D.length) (σ.slice ra.1 ra.2) acc (D.drop m) b)
  | .keep f σ r, s => Live x d t f σ σ.pool.length σ.b s ∧ r.1 ≤ r.2 ∧ r.2 ≤ σ.pool.length ∧ Found x.F (some r) s ∧ go x.d x.l x.σ = St.keep σ x.l r
  | .probe f σ r n e, s => Live x d t f σ σ.pool.length σ.b s ∧ r.1 ≤ r.2 ∧ r.2 ≤ σ.pool.length ∧ Found x.F (some r) s ∧ σ.left = n + 1 ∧ e < 2048 ∧
      s.regs.rcx.toBitVec.toNat = (home x.h + e) % 2048 ∧ (∀ j, j < e → taken f.bits ((home x.h + j) % 2048) = true) ∧ go x.d x.l x.σ = St.keep σ x.l r
  | .fail f, s => Regs x t s ∧ FrLen f ∧ go x.d x.l x.σ = none
  | .param f y, s => Live x d t f x.σ x.σ.pool.length x.σ.b s ∧ x.l = .param y ∧ go x.d x.l x.σ = kPar x.l y x.σ
  | .imax f a c, s => Live x d t f x.σ x.σ.pool.length x.σ.b s ∧ x.l = .imax a c ∧ go x.d x.l x.σ = kRight d x.l a (go d c x.σ)
  | .make, s => Mk x t s

/-- The memory of the call. -/
def EM (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F x.f) ∗ R))

/-- The memory at a cut. -/
def cutMem (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cut → SepProp
  | .entry => EM x lo R ra t
  | .make => EM x lo R ra t
  | .sCopy f .. => BM x lo R ra t (anyL (bas t)) f
  | .mFirst f _ v .. => BM x lo R ra t (fstL (bas t) v) f
  | .mSecond f σ v _ _ acc _ => BM x lo R ra t (sndL (bas t) v (At (x.F + 33096#64) (σ.pool.length + acc.length))) f
  | .iCond f σ rc a acc j _ re => BM x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2)
      (At (x.F + 33096#64) (σ.pool.length + acc.length)) (At (x.F + 33096#64) (rc.1 + j)) re) f
  | .iCopy f σ rc a D _ _ cu => BM x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2)
      (At (x.F + 33096#64) (σ.pool.length + D.length)) cu (At (x.F + 33096#64) (σ.pool.length + D.length))) f
  | .iEach f σ rc a D acc _ _ => BM x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2)
      (At (x.F + 33096#64) (σ.pool.length + D.length)) (At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (At (x.F + 33096#64) (σ.pool.length + D.length))) f
  | .keep f .. => BM x lo R ra t (anyL (bas t)) f
  | .probe f _ _ n _ => BM x lo R ra t (anyL (bas t)) { f with left := BitVec.ofNat 32 n }
  | .fail f => BM x lo R ra t (anyL (bas t)) f
  | .param f _ => BM x lo R ra t (anyL (bas t)) f
  | .imax f _ _ => BM x lo R ra t (anyL (bas t)) f

def cutLab : Cut → String
  | .entry => "lvl_nf_go"
  | .sCopy .. => "lvl_nf_go__s_copy"
  | .mFirst .. => "lvl_nf_go__m_first"
  | .mSecond .. => "lvl_nf_go__m_second"
  | .iCond .. => "lvl_nf_go__i_cond"
  | .iCopy .. => "lvl_nf_go__i_copy"
  | .iEach .. => "lvl_nf_go__i_each"
  | .keep .. => "lvl_nf_go__keep"
  | .probe .. => "lvl_nf_go__k_probe"
  | .fail _ => "lvl_nf_go__fail"
  | .param .. => "lvl_nf_go__param"
  | .imax .. => "lvl_nf_go__imax"
  | .make => "lvl_nf_go__make"

noncomputable def cutMeas (x : GoA) : Cut → Nat
  | .entry => 100000 + 3 * sizeOf x.l
  | .sCopy _ _ _ i => 10000 + (5200 - i)
  | .mFirst _ _ _ a c => 50000 + sizeOf x.l + sizeOf (Level.max a c)
  | .mSecond _ _ _ a c _ _ => 40000 + sizeOf (Level.max a c)
  | .iCond _ _ _ _ _ j _ _ => 30000 + (5200 - j)
  | .iCopy _ _ _ _ _ j _ _ => 20000 + (5200 - j)
  | .iEach _ _ _ _ D _ m _ => 10000 + (D.length - m)
  | .keep .. => 5000
  | .probe _ _ _ _ e => 1 + (2048 - e)
  | .fail _ => 0
  | .param .. => 90000
  | .imax .. => 90000
  | .make => 100000 + 2 * sizeOf x.l

noncomputable def cuts (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab := cutLab
  pre c s := Env x d lo t ∧ cutPre x d t c s
  mem c _ := Satisfies (cutMem x lo R ra t c)
  meas c _ := cutMeas x c

/-- What every region of the body is to show. -/
abbrev Goal (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (c : Cut) : Prop :=
  (cuts x d lo R ra t).Region ((goAt (d + 1)).Out x lo R ra t) c

end ConLecheX86.F2.Prove.Lvl.Nf
