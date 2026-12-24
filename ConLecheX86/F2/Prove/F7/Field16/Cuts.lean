import ConLecheX86.F2.Prove.F7.Field16.Facts
import ConLecheX86.F2.Prove.F7.Field16.Code

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField

/-- The model state in the frame: the state, its image, the fuel, the frame's word, the pairs while they stand. -/
structure Sf (V : KView) where
  σ : RState
  xi : KImg V
  φ : Nat
  fw : BitVec 64
  ps : List (BitVec 64)

inductive CutF (V : KView) where
  | entry
  | peel (m v : Nat)
  | value (m v : Nat)
  | count (q : Pf) (j a b : Nat)
  | heads (q : Pf) (j a b : Nat)
  | other
  | args (q : Pf) (g : Sf V) (r a b : Nat)
  | one (q : Pf) (g : Sf V) (f : Nat)
  | mask (q : Pf) (g : Sf V) (w : Nat)
  | bit (q : Pf) (g : Sf V) (w : Nat) (r : List Nat)
  | bitw (q : Pf) (g : Sf V) (w j i a b : Nat) (r : List Nat)
  | bitat (q : Pf) (g : Sf V) (w j a b : Nat) (r : List Nat)
  | two (q : Pf) (g : Sf V) (w w' : Nat)
  | fill (q : Pf) (g : Sf V) (w w' r a b : Nat)
  | make (q : Pf) (g : Sf V) (i p1 q1 : Nat)
  | stuck (q : Pf) (g : Sf V)
  | ask (q : Pf) (g : Sf V) (i : Nat)
  | askw (q : Pf) (g : Sf V) (j i a b : Nat)
  | askat (q : Pf) (g : Sf V) (j a b : Nat)
  | askn (q : Pf) (g : Sf V) (i : Nat)
  | yes (q : Pf) (g : Sf V)
  | old (q : Pf) (g : Sf V)
  | ret (q : Pf) (g : Sf V) (v : Option Bool)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The frame's word: `M` arguments; the high half is 0 where every pair is one node. -/
def FwOK (fw : BitVec 64) (M : Nat) (xs ys : List Handle) : Prop :=
  (BitVec.setWidth 32 fw).toNat = M ∧ (BitVec.setWidth 32 (fw >>> 32) = 0#32 ↔ xs = ys)

/-- **After some steps from the tops** the node `c` stands before the first `n` arguments of `as`, of which the last `i` of those behind the structure are passed. -/
def Down (x : KArgs V PA) (as : List Handle) (n c : Nat) : Prop := LiveE x.σ.store c ∧ Red.appArgsAccS x.σ.store c [] = some (as.take n)

/-- What stands in the frame. -/
def PreS (n : Nat) (x : KArgs V PA) (t : MachineData) (g : Sf V) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧ s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 40 ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ RdOK s.regs.rsp.toBitVec 48 ∧
  WrOK s.regs.rsp.toBitVec 48 ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ g.φ ≤ n ∧ g.φ ≤ fuelTop ∧ g.φ ≤ x.φ ∧ KRep V x.fe g.xi g.σ ∧
  KAcc V x.S x.B x.x ∧ KGeom V x.x g.xi ∧ x.σ.store.Ext g.σ.store ∧ KPadsKept x.σ.store g.σ.store x.x.img g.xi.img

def PreA (n : Nat) (x : KArgs V PA) (t : MachineData) (ha hb : Nat) (as bs : List Handle) (q : Pf) (g : Sf V) (s : MachineData) : Prop :=
  PreS V n x t g s ∧ Cond q ha hb as bs ∧ FwOK g.fw (as.length - q.m) (as.drop q.m) (bs.drop q.m) ∧ s.regs.rbx.toBitVec.toNat = x.a.a + 2 ^ 32 * x.a.b

/-- The frame's cells at `b`. -/
def Fr (ra : Int64) (t : MachineData) (fw b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ fw)

/-- The memory in the frame at `b`. -/
def MemS (x : KArgs V PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sf V) (b : BitVec 64) : SepProp :=
  Fr ra t g.fw b ∗ ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory while the pairs stand: `c` is the stack pointer, 128 bytes below the frame. -/
def MemP (x : KArgs V PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sf V) (c : BitVec 64) : SepProp :=
  Fr ra t g.fw (c + 128#64) ∗ (c ↦₆₄* g.ps) ∗ ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ memRegion x.lo (c.toNat - x.lo.toNat)) ∗ R)

/-- The state 128 bytes higher: the frame's facts are said there. -/
def up128 (s : MachineData) : MachineData := { s with regs := { s.regs with rsp := ⟨s.regs.rsp.toBitVec + 128#64⟩ } }

/-- The cut table of `proj_field`. -/
noncomputable def cutsF (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (CutF V) where
  lab
    | .entry => "proj_field"
    | .peel .. => "proj_field__peel"
    | .value .. => "proj_field__value"
    | .count .. => "proj_field__count"
    | .heads .. => "proj_field__heads"
    | .other => "proj_field__other"
    | .args .. => "proj_field__args"
    | .one .. => "proj_field__one"
    | .mask .. => "proj_field__mask"
    | .bit .. => "proj_field__bit"
    | .bitw .. => "proj_field__bit_w"
    | .bitat .. => "proj_field__bit_at"
    | .two .. => "proj_field__two"
    | .fill .. => "proj_field__fill"
    | .make .. => "proj_field__make"
    | .stuck .. => "proj_field__stuck"
    | .ask .. => "proj_field__ask"
    | .askw .. => "proj_field__ask_walk"
    | .askat .. => "proj_field__ask_at"
    | .askn .. => "proj_field__ask_n"
    | .yes .. => "proj_field__yes"
    | .old .. => "proj_field__old"
    | .ret .. => "proj_field__ret"
  pre
    | .entry => (cuts V K n x ha hb as bs R ra t).pre .entry
    | .peel m v => (cuts V K n x ha hb as bs R ra t).pre (.peel m v)
    | .value m v => (cuts V K n x ha hb as bs R ra t).pre (.value m v)
    | .count q j a b => (cuts V K n x ha hb as bs R ra t).pre (.count q j a b)
    | .heads q j a b => (cuts V K n x ha hb as bs R ra t).pre (.heads q j a b)
    | .other => (cuts V K n x ha hb as bs R ra t).pre .other
    | .args q g r a b => fun s => PreS V n x t g s ∧ g.σ = x.σ ∧ Found V x q ∧ (Cond q ha hb as bs ∧ Closed2 V x) ∧ 1 ≤ r ∧ q.m + r ≤ as.length ∧
        s.regs.rbx.toBitVec.toNat = x.a.a + 2 ^ 32 * x.a.b ∧ s.regs.r13.toBitVec.toNat = q.vp ∧ (BitVec.setWidth 32 g.fw).toNat = as.length - q.m ∧
        s.regs.rdi.toBitVec.toNat = a ∧ s.regs.rsi.toBitVec.toNat = b ∧ s.regs.r10.toBitVec.toNat = r ∧ Down V x as (q.m + r) a ∧ Down V x bs (q.m + r) b ∧
        s.regs.r8.toBitVec.toNat < 2 ^ 32 ∧ (BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32 ↔ (as.drop q.m).drop r = (bs.drop q.m).drop r)
    | .one q g f => fun s => PreA V n x t ha hb as bs q g s ∧ g.σ = x.σ ∧ Found V x q ∧ s.regs.rdi.toBitVec.toNat = f ∧ s.regs.r13.toBitVec.toNat = q.vp ∧ LiveE g.σ.store f ∧
        projFieldDefH x.fe f g.σ = .ok (true, g.σ) ∧ Mdl V K n x x.σ = (if as.drop q.m = bs.drop q.m then .ok (none, x.σ) else tail (K x.fe n x.e) x.fe x.a.d x.e f f q.sn q.i (as.drop q.m) (bs.drop q.m) x.σ)
    | .mask q g w => fun s => PreA V n x t ha hb as bs q g s ∧ s.regs.r13.toBitVec.toNat = w ∧ s.regs.rbp.toBitVec.toNat = w ∧ LiveE g.σ.store w ∧
        Mdl V K n x x.σ = maskM (K x.fe n x.e) x.fe x.a.d x.e w ((as.drop q.m).zip (bs.drop q.m)) g.σ
    | .bit q g w r => fun s => PreA V n x t ha hb as bs q g s ∧ s.regs.r13.toBitVec.toNat = w ∧ LiveE g.σ.store w ∧ s.regs.rbp.toBitVec.toNat = packR r ∧ r.length ≤ 6 ∧
        (∀ j ∈ r, j < as.length - q.m) ∧ Mdl V K n x x.σ = bitM (K x.fe n x.e) x.a.d w ((as.drop q.m).zip (bs.drop q.m)) r g.σ
    | .bitw q g w j i a b r => fun s => PreA V n x t ha hb as bs q g s ∧ s.regs.r13.toBitVec.toNat = w ∧ LiveE g.σ.store w ∧ s.regs.rbp.toBitVec.toNat = packR r ∧ r.length + 1 ≤ 6 ∧
        (∀ j ∈ r, j < as.length - q.m) ∧ j < as.length - q.m ∧ 1 ≤ i ∧ s.regs.rax.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = a ∧ s.regs.rdx.toBitVec.toNat = b ∧
        q.m + j + 1 + i ≤ as.length ∧ Down V x as (q.m + j + 1 + i) a ∧ Down V x bs (q.m + j + 1 + i) b ∧
        Mdl V K n x x.σ = bitM (K x.fe n x.e) x.a.d w ((as.drop q.m).zip (bs.drop q.m)) (j :: r) g.σ
    | .bitat q g w j a b r => fun s => PreA V n x t ha hb as bs q g s ∧ s.regs.r13.toBitVec.toNat = w ∧ LiveE g.σ.store w ∧ s.regs.rbp.toBitVec.toNat = packR r ∧ r.length + 1 ≤ 6 ∧
        (∀ j ∈ r, j < as.length - q.m) ∧ j < as.length - q.m ∧ s.regs.rcx.toBitVec.toNat = a ∧ s.regs.rdx.toBitVec.toNat = b ∧
        Down V x as (q.m + j + 1) a ∧ Down V x bs (q.m + j + 1) b ∧ Mdl V K n x x.σ = bitM (K x.fe n x.e) x.a.d w ((as.drop q.m).zip (bs.drop q.m)) (j :: r) g.σ
    | .two q g w w' => fun s => PreA V n x t ha hb as bs q g s ∧ s.regs.rbp.toBitVec.toNat = w ∧ s.regs.r13.toBitVec.toNat = w' ∧ LiveE g.σ.store w ∧ LiveE g.σ.store w' ∧
        Mdl V K n x x.σ = twoM (K x.fe n x.e) x.a.d w w' ((as.drop q.m).zip (bs.drop q.m)) g.σ
    | .fill q g w w' r a b => fun s => PreS V n x t g (up128 s) ∧ WrOK s.regs.rsp.toBitVec 128 ∧ RdOK s.regs.rsp.toBitVec 128 ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ Cond q ha hb as bs ∧
        FwOK g.fw (as.length - q.m) (as.drop q.m) (bs.drop q.m) ∧ 1 ≤ r ∧ q.m + r ≤ as.length ∧ s.regs.rcx.toBitVec.toNat = r ∧ s.regs.rdx.toBitVec.toNat = a ∧
        s.regs.rbx.toBitVec.toNat = b ∧ Down V x as (q.m + r) a ∧ Down V x bs (q.m + r) b ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) r ∧
        s.regs.rbp.toBitVec.toNat = w ∧ s.regs.r13.toBitVec.toNat = w' ∧ LiveE g.σ.store w ∧ LiveE g.σ.store w' ∧
        Mdl V K n x x.σ = twoM (K x.fe n x.e) x.a.d w w' ((as.drop q.m).zip (bs.drop q.m)) g.σ
    | .make q g i p1 q1 => fun s => PreS V n x t g (up128 s) ∧ WrOK s.regs.rsp.toBitVec 128 ∧ RdOK s.regs.rsp.toBitVec 128 ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ Cond q ha hb as bs ∧
        FwOK g.fw (as.length - q.m) (as.drop q.m) (bs.drop q.m) ∧ Pairs g.ps (as.drop q.m) (bs.drop q.m) 0 ∧ s.regs.rbx.toBitVec.toNat = i ∧ i < as.length - q.m ∧
        s.regs.rbp.toBitVec.toNat = p1 ∧ s.regs.r13.toBitVec.toNat = q1 ∧ LiveE g.σ.store p1 ∧ LiveE g.σ.store q1 ∧
        Mdl V K n x x.σ = twoM (K x.fe n x.e) x.a.d p1 q1 (((as.drop q.m).zip (bs.drop q.m)).drop i) g.σ
    | .stuck q g => fun s => PreA V n x t ha hb as bs q g s ∧ Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d ((as.drop q.m).zip (bs.drop q.m)) g.σ
    | .ask q g i => fun s => PreA V n x t ha hb as bs q g s ∧ i < as.length - q.m ∧ s.regs.rbp.toBitVec.toNat + i + 1 = as.length - q.m ∧
        Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d (((as.drop q.m).zip (bs.drop q.m)).drop i) g.σ
    | .askw q g j i a b => fun s => PreA V n x t ha hb as bs q g s ∧ j < as.length - q.m ∧ s.regs.rbp.toBitVec.toNat + j + 1 = as.length - q.m ∧ 1 ≤ i ∧
        s.regs.rax.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = a ∧ s.regs.rdx.toBitVec.toNat = b ∧ q.m + j + 1 + i ≤ as.length ∧ Down V x as (q.m + j + 1 + i) a ∧
        Down V x bs (q.m + j + 1 + i) b ∧ Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d (((as.drop q.m).zip (bs.drop q.m)).drop j) g.σ
    | .askat q g j a b => fun s => PreA V n x t ha hb as bs q g s ∧ j < as.length - q.m ∧ s.regs.rbp.toBitVec.toNat + j + 1 = as.length - q.m ∧
        s.regs.rcx.toBitVec.toNat = a ∧ s.regs.rdx.toBitVec.toNat = b ∧ Down V x as (q.m + j + 1) a ∧ Down V x bs (q.m + j + 1) b ∧
        Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d (((as.drop q.m).zip (bs.drop q.m)).drop j) g.σ
    | .askn q g i => fun s => PreA V n x t ha hb as bs q g s ∧ i < as.length - q.m ∧ s.regs.rbp.toBitVec.toNat + i + 1 = as.length - q.m ∧
        Mdl V K n x x.σ = askM (K x.fe n x.e) x.a.d (((as.drop q.m).zip (bs.drop q.m)).drop (i + 1)) g.σ
    | .yes _ g => fun s => PreS V n x t g s ∧ Mdl V K n x x.σ = .ok (some true, g.σ)
    | .old _ g => fun s => PreS V n x t g s ∧ Mdl V K n x x.σ = .ok (none, g.σ)
    | .ret _ g v => fun s => PreS V n x t g s ∧ Mdl V K n x x.σ = .ok (v, g.σ) ∧ s.regs.rax.toBitVec.toNat = obCode v
  mem
    | .entry | .peel .. | .value .. | .count .. | .heads .. | .other => fun s => Satisfies (Mem0 V x R ra s.regs.rsp.toBitVec)
    | .fill _ g .. | .make _ g .. => fun s => Satisfies (MemP V x R ra t g s.regs.rsp.toBitVec)
    | .args _ g .. | .one _ g _ | .mask _ g _ | .bit _ g .. | .bitw _ g .. | .bitat _ g .. | .two _ g .. | .stuck _ g | .ask _ g _ | .askw _ g .. | .askat _ g .. | .askn _ g _
    | .yes _ g | .old _ g | .ret _ g _ => fun s => Satisfies (MemS V x R ra t g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 36 + x.a.v + 1
    | .peel _ v => fun _ => 2 ^ 36 + v
    | .value .. => fun _ => 2 ^ 35 + 2 ^ 34
    | .count _ _ a _ => fun _ => 2 ^ 34 + 1 + a
    | .heads .. => fun _ => 2 ^ 34
    | .args _ _ r _ _ => fun _ => 2 ^ 20 + r
    | .one .. => fun _ => 2 ^ 19 + 1
    | .mask .. => fun _ => 2 ^ 19
    | .bit _ _ _ r => fun _ => 2 ^ 18 + 64 * r.length
    | .bitw _ _ _ _ i _ _ r => fun _ => 2 ^ 18 + 64 * r.length + 2 + i
    | .bitat _ _ _ _ _ _ r => fun _ => 2 ^ 18 + 64 * r.length + 2
    | .two .. => fun _ => 2 ^ 17
    | .fill _ _ _ _ r _ _ => fun _ => 2 ^ 16 + r
    | .make q _ i _ _ => fun _ => 2 ^ 15 + (as.length - q.m - i)
    | .stuck .. => fun _ => 2 ^ 17
    | .ask q _ i => fun _ => 2 ^ 16 + 64 * (as.length - q.m - i) + 32
    | .askw q _ j i _ _ => fun _ => 2 ^ 16 + 64 * (as.length - q.m - j) + 2 + i
    | .askat q _ j _ _ => fun _ => 2 ^ 16 + 64 * (as.length - q.m - j) + 2
    | .askn q _ i => fun _ => 2 ^ 16 + 64 * (as.length - q.m - i)
    | .yes .. => fun _ => 3
    | .old .. => fun _ => 3
    | .ret .. => fun _ => 2
    | .other => fun _ => 2

end ConLecheX86.F2.Prove.F7.ProjField16
