import ConLecheX86.F2.Prove.F7.ProjFieldModel
import ConLecheX86.F2.Prove.F7.ProjFieldOf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjFieldOf (fieldOfC)

/-! ## The pairs -/

/-- A word of the frame holds the pair `(x, y)`. -/
def PairAt (w : BitVec 64) (x y : Nat) : Prop := (BitVec.setWidth 32 w).toNat = x ∧ (BitVec.setWidth 32 (w >>> 32)).toNat = y

/-- The two stores of a pair. -/
theorem pairAt_put (w : BitVec 64) (x y : BitVec 32) : PairAt (putW (putW w 0 .W32 x) 4 .W32 y) x.toNat y.toNat := by
  have h2 := putW_read (putW w 0 .W32 x) (o := 4) (w := .W32) y (by decide)
  have h1 := putW_read w (o := 0) (w := .W32) x (by decide)
  have h3 := fld_putW_below (putW w 0 .W32 x) (o := 4) (w := .W32) y (by decide) (lo := 0) (k := 32) (by decide)
  refine ⟨?_, congrArg BitVec.toNat h2⟩
  have h1' : (BitVec.setWidth 32 (putW w 0 .W32 x)).toNat = x.toNat := by
    have := congrArg BitVec.toNat h1
    simpa using this
  rw [← h1', BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  simpa [X86WP.Heap.fld] using h3

/-- The words `r` to `M - 1` hold the pairs of the two lists. -/
def Pairs (ps : List (BitVec 64)) (xs ys : List Handle) (r : Nat) : Prop :=
  ps.length = 16 ∧ ∀ i, r ≤ i → i < xs.length → PairAt (ps.getD i 0#64) (xs.getD i 0) (ys.getD i 0)

/-- One pair more, below the ones that stand. -/
theorem Pairs.put {ps : List (BitVec 64)} {xs ys : List Handle} {r : Nat} (h : Pairs ps xs ys (r + 1)) (hr : r < 16) {w : BitVec 64}
    (hw : PairAt w (xs.getD r 0) (ys.getD r 0)) : Pairs (ps.set r w) xs ys r := by
  refine ⟨by rw [List.length_set]; exact h.1, fun i hi hl => ?_⟩
  by_cases e : i = r
  · subst e
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [h.1]; exact hr)]
    exact hw
  · have := h.2 i (by omega) hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => e h.symm), ← List.getD_eq_getElem?_getD]
    exact this

theorem zip_drop {xs ys : List Handle} {i : Nat} (hx : i < xs.length) (hy : i < ys.length) :
    (xs.zip ys).drop i = (xs.getD i 0, ys.getD i 0) :: (xs.zip ys).drop (i + 1) := by
  have hl : i < (xs.zip ys).length := by rw [List.length_zip]; omega
  rw [List.drop_eq_getElem_cons hl, List.getElem_zip]
  simp [List.getD_eq_getElem?_getD, hx, hy]

/-! ## The ghosts -/

/-- What the value of the projection function gives: the number of lambdas, the projection's node, its structure name and field number. -/
structure Pf where
  m : Nat
  vp : Nat
  sn : Nat
  i : Nat

/-- The model state in the frame: the state, its image, the fuel, the words of the projection's node and of the count, the pairs. -/
structure St (V : KView) where
  σ : RState
  xi : KImg V
  φ : Nat
  vpw : BitVec 64
  cw : BitVec 64
  ps : List (BitVec 64)

inductive Cut (V : KView) where
  | entry
  | peel (m v : Nat)
  | value (m v : Nat)
  | count (q : Pf) (j a b : Nat)
  | heads (q : Pf) (j a b : Nat)
  | other
  | args (q : Pf) (g : St V) (r a b : Nat)
  | argeq (q : Pf) (g : St V) (r a b p1 q1 u w : Nat)
  | fld (q : Pf) (g : St V) (f g0 : Nat)
  | one (q : Pf) (g : St V) (f : Nat) (wf : Option Handle)
  | two (q : Pf) (g : St V) (w w' : Nat)
  | make (q : Pf) (g : St V) (i p1 q1 : Nat)
  | stuck (q : Pf) (g : St V)
  | ask (q : Pf) (g : St V) (i : Nat)
  | askn (q : Pf) (g : St V) (i : Nat)
  | yes (q : Pf) (g : St V)
  | old (q : Pf) (g : St V)
  | ret (q : Pf) (g : St V) (v : Option Bool)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The model of the call. -/
noncomputable abbrev Mdl (n : Nat) (x : KArgs V PA) : RM (Option Bool) := projFieldHF2 (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.a.v

/-- What stands before the frame. -/
def Pre0 (n : Nat) (x : KArgs V PA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  (s.regs.rdi.toBitVec.toNat = x.a.a ∧ s.regs.rsi.toBitVec.toNat = x.a.b ∧ s.regs.rdx.toBitVec.toNat = x.a.d) ∧ KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧
  x.φ ≤ fuelTop ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo s.regs.rsp.toBitVec

/-- The two spines at the call. -/
structure Spines (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) : Prop where
  fa : Red.appFnS x.σ.store x.a.a = some ha
  aa : Red.appArgsAccS x.σ.store x.a.a [] = some as
  la : ∀ v ∈ as, LiveE x.σ.store v
  fb : Red.appFnS x.σ.store x.a.b = some hb
  ab : Red.appArgsAccS x.σ.store x.a.b [] = some bs
  lb : ∀ v ∈ bs, LiveE x.σ.store v

/-- The projection function's value is read, its projection stands at `q.vp`. -/
def Found (x : KArgs V PA) (q : Pf) : Prop :=
  projFnH x.a.v x.σ = .ok (some (q.m, q.sn, q.i), x.σ) ∧ 1 ≤ q.m ∧ ∃ e, x.σ.store.viewE? q.vp = some (.proj q.sn q.i e)

/-- One side of the walk after `j` steps: the node `c`, the arguments still below it. -/
def Side (x : KArgs V PA) (top : Nat) (as : List Handle) (j c : Nat) : Prop :=
  Red.appFnS x.σ.store top = Red.appFnS x.σ.store c ∧ LiveE x.σ.store c ∧
    ∃ L, Red.appArgsAccS x.σ.store c [] = some L ∧ as.length = L.length + j

/-- The two applications are compared: the test on heads and lengths has passed. -/
def Cond (q : Pf) (ha hb : Nat) (as bs : List Handle) : Prop :=
  ha = hb ∧ as.length = bs.length ∧ q.m < as.length ∧ as.length ≤ q.m + 16

/-- What stands in the frame. -/
def PreF (n : Nat) (x : KArgs V PA) (t : MachineData) (q : Pf) (g : St V) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat + 216 = t.regs.rsp.toBitVec.toNat ∧ s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 216 ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ RdOK s.regs.rsp.toBitVec 224 ∧
  WrOK s.regs.rsp.toBitVec 224 ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ g.φ ≤ n ∧ g.φ ≤ fuelTop ∧ g.φ ≤ x.φ ∧ KRep V x.fe g.xi g.σ ∧
  KAcc V x.S x.B x.x ∧ KGeom V x.x g.xi ∧ x.σ.store.Ext g.σ.store ∧ KPadsKept x.σ.store g.σ.store x.x.img g.xi.img ∧ g.vpw.toNat = q.vp

/-- The memory before the frame. -/
def Mem0 (x : KArgs V PA) (R : SepProp) (ra : Int64) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory in the frame at `b`; `M` is the number of pairs. -/
def MemF (x : KArgs V PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : St V) (M : Nat) (b : BitVec 64) : SepProp :=
  (((b + 216#64) ↦₆₄ ra.toBitVec) ∗ ((b + 208#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 200#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 192#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 184#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 152#64) 32 ∗ ((b + 144#64) ↦₆₄ g.cw) ∗
    ((b + 136#64) ↦₆₄ g.vpw) ∗ ((b + 128#64) ↦₆₄ BitVec.ofNat 64 M) ∗ (b ↦₆₄* g.ps)) ∗
    ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The number that stands for an optional field: 0 for none. -/
def optN : Option Handle → Nat
  | none => 0
  | some w => w

/-- The pairs behind the first `r` that differ are counted in `c`. -/
def Counted (as bs : List Handle) (m r c : Nat) : Prop := c + r ≤ as.length - m ∧ (c = 0 ↔ (as.drop m).drop r = (bs.drop m).drop r)

/-- The cut table of `proj_field`. -/
noncomputable def cuts (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "proj_field"
    | .peel .. => "proj_field__peel"
    | .value .. => "proj_field__value"
    | .count .. => "proj_field__count"
    | .heads .. => "proj_field__heads"
    | .other => "proj_field__other"
    | .args .. => "proj_field__args"
    | .argeq .. => "proj_field__arg_eq"
    | .fld .. => "proj_field__f"
    | .one .. => "proj_field__one"
    | .two .. => "proj_field__two"
    | .make .. => "proj_field__make"
    | .stuck .. => "proj_field__stuck"
    | .ask .. => "proj_field__ask"
    | .askn .. => "proj_field__ask_n"
    | .yes .. => "proj_field__yes"
    | .old .. => "proj_field__old"
    | .ret .. => "proj_field__ret"
  pre
    | .entry => fun s => Pre0 V n x t s ∧ s.regs.rcx.toBitVec.toNat = x.a.v ∧ ∃ ty bd, x.σ.store.viewE? x.a.v = some (.lam ty bd)
    | .peel m v => fun s => Pre0 V n x t s ∧ s.regs.rcx.toBitVec.toNat = v ∧ s.regs.r8.toBitVec.toNat = m ∧ m + v ≤ x.a.v ∧ x.a.v < 2 ^ 32 ∧
        (∃ ty bd, x.σ.store.viewE? v = some (.lam ty bd)) ∧ ∃ fuel, v < fuel ∧ projFnH x.a.v x.σ = projFnGo fuel m v x.σ
    | .value m v => fun s => Pre0 V n x t s ∧ s.regs.rcx.toBitVec.toNat = v ∧ s.regs.r8.toBitVec.toNat = m ∧ 1 ≤ m ∧
        (∃ w, x.σ.store.viewE? v = some w ∧ tagOf (.e w) ≠ 6) ∧ ∃ fuel, v < fuel ∧ projFnH x.a.v x.σ = projFnGo fuel m v x.σ
    | .count q j a b => fun s => Pre0 V n x t s ∧ s.regs.rcx.toBitVec.toNat = q.vp ∧ s.regs.r8.toBitVec.toNat = q.m ∧ Found V x q ∧
        s.regs.rax.toBitVec.toNat = a ∧ s.regs.r9.toBitVec.toNat = b ∧ s.regs.r10.toBitVec.toNat = j ∧ j + a ≤ x.a.a ∧
        Side V x x.a.a as j a ∧ Side V x x.a.b bs j b ∧ ∃ f1 a1, x.σ.store.viewE? a = some (.app f1 a1)
    | .heads q j a b => fun s => Pre0 V n x t s ∧ s.regs.rcx.toBitVec.toNat = q.vp ∧ s.regs.r8.toBitVec.toNat = q.m ∧ Found V x q ∧
        s.regs.rax.toBitVec.toNat = a ∧ s.regs.r9.toBitVec.toNat = b ∧ s.regs.r10.toBitVec.toNat = j ∧
        Side V x x.a.a as j a ∧ Side V x x.a.b bs j b ∧ ∀ f1 a1, x.σ.store.viewE? a ≠ some (.app f1 a1)
    | .other => fun s => Pre0 V n x t s ∧ Mdl V K n x x.σ = .ok (none, x.σ)
    | .args q g r a b => fun s => PreF V n x t q g s ∧ g.σ = x.σ ∧ Found V x q ∧ Cond q ha hb as bs ∧ 1 ≤ r ∧ q.m + r ≤ as.length ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ s.regs.r10.toBitVec.toNat = r ∧
        Red.appArgsAccS x.σ.store a [] = some (as.take (q.m + r)) ∧ Red.appArgsAccS x.σ.store b [] = some (bs.take (q.m + r)) ∧
        Counted as bs q.m r s.regs.r13.toBitVec.toNat ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) r
    | .argeq q g r a b p1 q1 u w => fun s => PreF V n x t q g s ∧ g.σ = x.σ ∧ Found V x q ∧ Cond q ha hb as bs ∧ q.m + r < as.length ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ s.regs.r10.toBitVec.toNat = r + 1 ∧
        s.regs.rax.toBitVec.toNat = u ∧ s.regs.rdx.toBitVec.toNat = w ∧ u < 2 ^ 32 ∧ w < 2 ^ 32 ∧
        x.σ.store.viewE? a = some (.app p1 u) ∧ x.σ.store.viewE? b = some (.app q1 w) ∧
        (as.drop q.m).getD r 0 = u ∧ (bs.drop q.m).getD r 0 = w ∧
        Red.appArgsAccS x.σ.store p1 [] = some (as.take (q.m + r)) ∧ Red.appArgsAccS x.σ.store q1 [] = some (bs.take (q.m + r)) ∧
        Counted as bs q.m r s.regs.r13.toBitVec.toNat ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) (r + 1)
    | .fld q g f g0 => fun s => PreF V n x t q g s ∧ g.σ = x.σ ∧ Found V x q ∧ Cond q ha hb as bs ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧
        (g.cw = 0#64 ↔ as.drop q.m = bs.drop q.m) ∧ s.regs.rbx.toBitVec.toNat = f ∧ s.regs.rbp.toBitVec.toNat = g0 ∧ LiveE g.σ.store f ∧ LiveE g.σ.store g0 ∧
        Mdl V K n x x.σ = headed (K x.fe n x.e) x.fe x.a.d f g0 q.sn q.i (as.drop q.m) (bs.drop q.m) x.σ
    | .one q g f wf => fun s => PreF V n x t q g s ∧ Cond q ha hb as bs ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧
        (g.cw = 0#64 ↔ as.drop q.m = bs.drop q.m) ∧ s.regs.r13.toBitVec.toNat = optN wf ∧ (∀ w, wf = some w → LiveE g.σ.store w) ∧
        Mdl V K n x x.σ = tail (K x.fe n x.e) x.fe x.a.d f f q.sn q.i (as.drop q.m) (bs.drop q.m) x.σ ∧
        projFieldOfHF2 (K x.fe n x.e) x.fe x.a.d f q.sn q.i x.σ = .ok (some wf, g.σ)
    | .two q g w w' => fun s => PreF V n x t q g s ∧ Cond q ha hb as bs ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧
        s.regs.r13.toBitVec.toNat = w ∧ s.regs.rbx.toBitVec.toNat = w' ∧ LiveE g.σ.store w ∧ LiveE g.σ.store w' ∧
        Mdl V K n x x.σ = twoM (K x.fe n x.e) x.a.d w w' ((as.drop q.m).zip (bs.drop q.m)) g.σ
    | .make q g i p1 q1 => fun s => PreF V n x t q g s ∧ Cond q ha hb as bs ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧
        s.regs.rbp.toBitVec.toNat = i ∧ i < as.length - q.m ∧
        s.regs.r13.toBitVec.toNat = p1 ∧ s.regs.rbx.toBitVec.toNat = q1 ∧ LiveE g.σ.store p1 ∧ LiveE g.σ.store q1 ∧
        Mdl V K n x x.σ = twoM (K x.fe n x.e) x.a.d p1 q1 (((as.drop q.m).zip (bs.drop q.m)).drop i) g.σ
    | .stuck q g => fun s => PreF V n x t q g s ∧ Cond q ha hb as bs ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧
        Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d ((as.drop q.m).zip (bs.drop q.m)) g.σ
    | .ask q g i => fun s => PreF V n x t q g s ∧ Cond q ha hb as bs ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧
        s.regs.rbp.toBitVec.toNat = i ∧ i < as.length - q.m ∧
        Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d (((as.drop q.m).zip (bs.drop q.m)).drop i) g.σ
    | .askn q g i => fun s => PreF V n x t q g s ∧ Cond q ha hb as bs ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧
        s.regs.rbp.toBitVec.toNat = i ∧ i < as.length - q.m ∧
        Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d (((as.drop q.m).zip (bs.drop q.m)).drop (i + 1)) g.σ
    | .yes q g => fun s => PreF V n x t q g s ∧ g.ps.length = 16 ∧ Mdl V K n x x.σ = .ok (some true, g.σ)
    | .old q g => fun s => PreF V n x t q g s ∧ g.ps.length = 16 ∧ Mdl V K n x x.σ = .ok (none, g.σ)
    | .ret q g v => fun s => PreF V n x t q g s ∧ g.ps.length = 16 ∧ Mdl V K n x x.σ = .ok (v, g.σ) ∧ s.regs.rax.toBitVec.toNat = obCode v
  mem
    | .entry | .peel .. | .value .. | .count .. | .heads .. | .other => fun s => Satisfies (Mem0 V x R ra s.regs.rsp.toBitVec)
    | .args q g .. | .argeq q g .. | .fld q g .. | .one q g .. | .two q g .. | .make q g .. | .stuck q g | .ask q g _ | .askn q g _ | .yes q g | .old q g
    | .ret q g _ => fun s => Satisfies (MemF V x R ra t g (as.length - q.m) s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 36 + x.a.v + 1
    | .peel _ v => fun _ => 2 ^ 36 + v
    | .value .. => fun _ => 2 ^ 35 + 2 ^ 34
    | .count _ _ a _ => fun _ => 2 ^ 34 + 1 + a
    | .heads .. => fun _ => 2 ^ 34
    | .args _ _ r _ _ => fun _ => 2 ^ 20 + 2 * r + 1
    | .argeq _ _ r .. => fun _ => 2 ^ 20 + 2 * r + 2
    | .fld .. => fun _ => 2 ^ 19 + 2
    | .one .. => fun _ => 2 ^ 19 + 1
    | .two .. => fun _ => 2 ^ 19
    | .make q _ i _ _ => fun _ => 2 ^ 18 + (as.length - q.m - i)
    | .stuck .. => fun _ => 2 ^ 18
    | .ask q _ i => fun _ => 2 ^ 17 + 2 * (as.length - q.m - i) + 1
    | .askn q _ i => fun _ => 2 ^ 17 + 2 * (as.length - q.m - i)
    | .yes .. => fun _ => 3
    | .old .. => fun _ => 3
    | .ret .. => fun _ => 2
    | .other => fun _ => 2

/-! ## The frame -/

omit [XHost] in
/-- One word taken off the top of the area. -/
theorem below {lo r : BitVec 64} (k n : Nat) {c d : BitVec 64} (hc : c = r - BitVec.ofNat 64 k) (hd : d = r - BitVec.ofNat 64 (k + n)) (h : lo.toNat + (k + n) ≤ r.toNat) :
    memRegion lo (c.toNat - lo.toNat) = memRegion d n ∗ memRegion lo (d.toNat - lo.toNat) := by
  subst hc hd
  have hlt := r.isLt
  have e1 : (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (r - BitVec.ofNat 64 (k + n)).toNat = r.toNat - (k + n) := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : r - BitVec.ofNat 64 k - BitVec.ofNat 64 n = r - BitVec.ofNat 64 (k + n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, e1, e2, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := n) (by rw [e1]; omega), e3, e1, e2, show r.toNat - k - n = r.toNat - (k + n) by omega]

omit [XHost] in
/-- The frame's parts cut from the stack area below `r`. -/
theorem frame216 {lo r : BitVec 64} (h : lo.toNat + 216 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 64#64) 32 ∗ (memRegion (r - 72#64) 8 ∗ (memRegion (r - 80#64) 8 ∗ (memRegion (r - 88#64) 8 ∗ (memRegion (r - 216#64) 128 ∗
        memRegion lo ((r - 216#64).toNat - lo.toNat))))))))) := by
  rw [below (lo := lo) (r := r) (c := r) 0 8 (d := r - 8#64) (by simp) rfl (by omega), below (lo := lo) (r := r) (c := r - 8#64) 8 8 (d := r - 16#64) rfl rfl (by omega),
    below (lo := lo) (r := r) (c := r - 16#64) 16 8 (d := r - 24#64) rfl rfl (by omega), below (lo := lo) (r := r) (c := r - 24#64) 24 8 (d := r - 32#64) rfl rfl (by omega),
    below (lo := lo) (r := r) (c := r - 32#64) 32 32 (d := r - 64#64) rfl rfl (by omega), below (lo := lo) (r := r) (c := r - 64#64) 64 8 (d := r - 72#64) rfl rfl (by omega),
    below (lo := lo) (r := r) (c := r - 72#64) 72 8 (d := r - 80#64) rfl rfl (by omega), below (lo := lo) (r := r) (c := r - 80#64) 80 8 (d := r - 88#64) rfl rfl (by omega),
    below (lo := lo) (r := r) (c := r - 88#64) 88 128 (d := r - 216#64) rfl rfl (by omega)]

omit [XHost] in
/-- An area of whole words is words of some contents. -/
theorem region_words : ∀ (k : Nat) (a : BitVec 64), 8 * k ≤ 2 ^ 64 → memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws)
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (pure_intro rfl)
  | k + 1, a, hk => by
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, memRegion_split a 8 (8 * k) (by omega), memRegion_eight]
    refine entails_trans (sepConj_mono_right (region_words k _ (by omega))) ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun ws => ?_
    refine Entails.sepExists_right (v :: ws) ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun hl => ?_
    exact pure_intro (by simp [hl])

omit [XHost] in
/-- Words are an area. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [pointsToWords64_eq_pointsToBytes, ← unpackL_length]
  exact pointsToBytes_memRegion a (unpackL ws)

omit [XHost] in
/-- The stack area below `b + 216` from the frame at `b`. -/
theorem frame_back {x : KArgs V PA} {R : SepProp} {ra : Int64} {t : MachineData} {g : St V} {M : Nat} {b : BitVec 64} {mm : DataMem}
    (hlo : x.lo.toNat ≤ b.toNat) (hb : b.toNat + 216 < 2 ^ 64) (hp : g.ps.length = 16) (hm : mm ⊨ MemF V x R ra t g M b) :
    mm ⊨ memRegion (b + 216#64) 8 ∗ ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ emp ∗
      memRegion x.lo ((b + 216#64).toNat - x.lo.toNat)) ∗ R) := by
  have e : (b + 216#64).toNat = b.toNat + 216 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [frame216 (lo := x.lo) (r := b + 216#64) (by omega), show b + 216#64 - 8#64 = b + 208#64 by bv_omega,
    show b + 216#64 - 16#64 = b + 200#64 by bv_omega, show b + 216#64 - 24#64 = b + 192#64 by bv_omega, show b + 216#64 - 32#64 = b + 184#64 by bv_omega,
    show b + 216#64 - 64#64 = b + 152#64 by bv_omega, show b + 216#64 - 72#64 = b + 144#64 by bv_omega, show b + 216#64 - 80#64 = b + 136#64 by bv_omega,
    show b + 216#64 - 88#64 = b + 128#64 by bv_omega, show b + 216#64 - 216#64 = b by bv_omega]
  have hw := words_region b g.ps
  rw [hp] at hw
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) hw)))))))))) ?_
  xent

end ConLecheX86.F2.Prove.F7.ProjField
