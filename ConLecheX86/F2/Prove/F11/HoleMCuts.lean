import ConLecheX86.F2.Prove.F11.HoleMStable
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvWay
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.Prove.F11.HoleMCuts
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.Rfv.HoleM
open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place IsPlace)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)

open ConLecheX86.Prove.F11.Rfv (optH)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)
open ConLecheX86.Prove.F11.Rfv.HoleM (bufSz Recs Mine Junk holeAt HoleOK P3 szAt)
open ConLecheX86.F2.Prove.F11.Replace

structure LS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  nst : NumSt

def RA.sub {V : Tables2} (x : RA V) (ls : LS V) : RA V :=
  ⟨ls.st, ls.img, ls.vi, x.F, ls.nst, x.lim⟩

variable [XHost]

abbrev HoleOut (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  ConLecheX86.F2.Prove.Walk.Whole.OutcomeW (holeC V dm dd) (RBack fvRun dd) dd x R ra t st

/-- What every ghost state reached from the entry `x` keeps. -/
structure LS.OK {V : Tables2} (x : RA V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  grow : Grow2 x.img ls.img
  ext : Ext x.st ls.st
  memo : RfvM x.F ls.st x.nst.num ls.nst
  mark : ls.nst.wk.mark = x.nst.wk.mark

/-- The facts of the entry `t` every region uses (the contract's arguments and access facts, the stack). -/
structure EF (V : Tables2) (dm dd : Nat) (x : RA V) (t : MachineData) : Prop where
  args : (holeC V dm dd).args x t.noMem
  acc : (holeC V dm dd).acc x t.noMem
  stk : StackOK dd t
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  dd64 : dd < 2 ^ 64

/-- The registers every cut after the pushes keeps. -/
def Fr (V : Tables2) (x : RA V) (t s : MachineData) : Prop :=
  s.regs.rbx = t.regs.rbx ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The cells of a call of the cycle at the entry `t`, for the ghost state `ls`. -/
abbrev RC {V : Tables2} (x : RA V) (t : MachineData) (ls : LS V) : SepProp :=
  RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x ls.img ls.vi ls.nst

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables2} (x : RA V) : LS V := ⟨x.st, x.img, x.vi, x.nst⟩

/-- The memory at the loop, root and frame cuts: the return cell, the three pushed words, the rest of the grant
(top-relative), the entry's cells, the records' copy, the caller's frame. -/
def Mem0 {V : Tables2} (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (prog : List NestHole)
    (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P3 t ∗
    memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
    ((RC x t (LS.ofArgs x) ∗ Mine t.regs.rbx.toBitVec prog mw cw nvs pvs) ∗ R)

def MemD {V : Tables2} (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (prog : List NestHole)
    (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) (m' : Nat) (hw : List (BitVec 64))
    (dvs : List (BitVec 32)) (r : BitVec 64) (sz j : Nat) (ys : List Handle) (ls : LS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P3 t ∗
    (X86WP.Heap.pointsToWords32 r (ys.map (BitVec.ofNat 32)) ∗ memRegion (r + BitVec.ofNat 64 (4 * j)) (sz - 4 * j)) ∗
    memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 32 - sz)) (dd - 32 - sz) ∗
    ((RC x t ls ∗ ((holeAt mw m' ↦₆₄ᵣ* hw) ∗ ((hw.getD 1 0#64) ↦₃₂ᵣ* dvs) ∗
      Junk t.regs.rbx.toBitVec prog mw cw nvs pvs m')) ∗ R)

/-- The memory at the `out` cut: the return cell, the pushed words, the rest of the grant, the ghost state's cells
(the records' copy dropped), the caller's frame. -/
def MemO {V : Tables2} (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P3 t ∗
    memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ (RC x t ls ∗ R)

/-- The cuts. Ghost: the level `m` of the loop; the hole `m'`, its record words `hw`, its arguments' cells `dvs`,
the cells done `j`, the results `ys`, the ghost state `ls`; at `out` the answer `o`. -/
inductive Cut (V : Tables2)
  | entry
  | loop (m : Nat)
  | root
  | frame (m' : Nat)
  | ds (m' : Nat) (hw : List (BitVec 64)) (dvs : List (BitVec 32)) (j : Nat) (ys : List Handle) (ls : LS V)
  | dsdone (m' : Nat) (hw : List (BitVec 64)) (dvs : List (BitVec 32)) (ys : List Handle) (ls : LS V)
  | out (o : Option Handle) (ls : LS V)

/-- The facts at the `ds`/`dsdone` cuts beside the registers. -/
structure DsOK {V : Tables2} (x : RA V) (t : MachineData) (ctx : NestCtx) (prog : List NestHole)
    (mw : List (BitVec 64)) (m' : Nat) (hw : List (BitVec 64)) (dvs : List (BitVec 32)) (j : Nat)
    (ys : List Handle) (ls : LS V) : Prop where
  hole : HoleOK (prog.getD m' default) (holeAt mw m') hw dvs
  lt : m' < t.regs.r12.toBitVec.toNat
  hi : t.regs.rdi.toBitVec.toNat = ctx.hiAt m'
  inv : holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st =
    holeS ctx prog (m' + 1) t.regs.rdi.toBitVec.toNat x.st
  room : bufSz (prog.getD m' default).key.ds.length + 24 + x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  jle : j ≤ (prog.getD m' default).key.ds.length
  ylen : ys.length = j
  run : rfvList (.holeImg ctx prog m') ((prog.getD m' default).key.ds.take j) x.st = some (ys, ls.st)
  ok : LS.OK x t.regs.r14.toBitVec ls
  ys32 : ∀ y ∈ ys, y < 2 ^ 32

def cuts (V : Tables2) (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (ctx : NestCtx)
    (prog : List NestHole) (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) : Cuts (Cut V) where
  lab
    | .entry => "ib_nest_hole_img" | .loop _ => "ib_nest_hole_img__loop" | .root => "ib_nest_hole_img__root"
    | .frame _ => "ib_nest_hole_img__frame" | .ds .. => "ib_nest_hole_img__ds"
    | .dsdone .. => "ib_nest_hole_img__dsdone" | .out .. => "ib_nest_hole_img__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi
    | .loop m => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Fr V x t s ∧
        s.regs.rbp.toBitVec = t.regs.rdi.toBitVec ∧ s.regs.r13.toBitVec.toNat = m ∧ m ≤ t.regs.r12.toBitVec.toNat ∧
        holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st =
          holeS ctx prog m t.regs.rdi.toBitVec.toNat x.st
    | .root => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Fr V x t s ∧
        s.regs.rbp.toBitVec = t.regs.rdi.toBitVec ∧ s.regs.rcx.toBitVec = mw.getD 1 0#64 ∧
        holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st =
          holeS ctx prog 0 t.regs.rdi.toBitVec.toNat x.st
    | .frame m' => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Fr V x t s ∧
        s.regs.r13.toBitVec.toNat = m' + 1 ∧ m' + 1 ≤ t.regs.r12.toBitVec.toNat ∧
        t.regs.rdi.toBitVec.toNat = ctx.hiAt m' ∧
        holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st =
          holeS ctx prog (m' + 1) t.regs.rdi.toBitVec.toNat x.st
    | .ds m' hw dvs j ys ls => fun s =>
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (szAt prog m') ∧
        Fr V x t s ∧ s.regs.rbp.toBitVec = holeAt mw m' ∧ s.regs.r12.toBitVec.toNat = m' ∧
        s.regs.r13.toBitVec.toNat = j ∧ DsOK x t ctx prog mw m' hw dvs j ys ls
    | .dsdone m' hw dvs ys ls => fun s =>
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (szAt prog m') ∧
        Fr V x t s ∧ s.regs.rbp.toBitVec = holeAt mw m' ∧
        DsOK x t ctx prog mw m' hw dvs (prog.getD m' default).key.ds.length ys ls
    | .out o ls => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Fr V x t s ∧
        s.regs.rax.toBitVec.toNat = optH o ∧
        holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st = some (o, ls.st) ∧
        LS.OK x t.regs.r14.toBitVec ls
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((RC x t (LS.ofArgs x) ∗ Mine t.regs.rbx.toBitVec prog mw cw nvs pvs) ∗ R))
    | .loop _ | .root | .frame _ => fun _ => SepProp.Satisfies (Mem0 dd x R ra t prog mw cw nvs pvs)
    | .ds m' hw dvs j ys ls => fun _ => SepProp.Satisfies (MemD dd x R ra t prog mw cw nvs pvs m' hw dvs
        (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (szAt prog m')) (szAt prog m') j ys ls)
    | .dsdone m' hw dvs ys ls => fun _ => SepProp.Satisfies (MemD dd x R ra t prog mw cw nvs pvs m' hw dvs
        (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (szAt prog m')) (szAt prog m')
        (prog.getD m' default).key.ds.length ys ls)
    | .out _ ls => fun _ => SepProp.Satisfies (MemO dd x R ra t ls)
  meas
    | .entry => fun _ => 2 ^ 67
    | .loop m => fun _ => 2 ^ 66 + m
    | .root => fun _ => 2 ^ 65
    | .frame _ => fun _ => 2 ^ 65
    | .ds m' _ _ j _ _ => fun _ => 2 + ((prog.getD m' default).key.ds.length - j)
    | .dsdone .. => fun _ => 1
    | .out .. => fun _ => 0

end ConLecheX86.F2.Prove.F11.Rfv.HoleM
