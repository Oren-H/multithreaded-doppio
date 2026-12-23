import ConLecheX86.Prove.F1.PaIndC
import ConLecheX86.F2.Prove.F1.PvRecs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.F2.Prove.F1.PaInd

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.PaInd (D)

/-- `pa_ind`'s ghost record: the parse state, the id maps' image, the declaration area's image and the records it
stands for, LREC's words, INDBUF (with the three groups' word offsets), LISTBUF, RULEBUF, ORD, the arena, the
line's records. -/
structure Args where
  p : PState
  m : IdImg
  d : DeclImg
  ds : Array DeclH
  LR : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  oc : Nat
  or : Nat
  lb : BitVec 64
  LW : List (BitVec 64)
  rb : BitVec 64
  RW : List (BitVec 64)
  ob : BitVec 64
  OW : List (BitVec 64)
  B : BitVec 64
  us : List (BitVec 32)
  tys : List IndTypeRec
  cts : List IndCtorRec
  rcs : List IndRecRec

/-- The record `pa_ind_res` is called with. -/
def rx (x : Args) : PaIndRes.Args :=
  { p := x.p, m := x.m, LR := x.LR, ib := x.ib, IW := x.IW, o := x.o, oc := x.oc, or := x.or, lb := x.lb,
    LW := x.LW, rb := x.rb, RW := x.RW, tys := x.tys, cts := x.cts, rcs := x.rcs }

/-- What the caller gives: `pa_ind_res`'s arguments, the buffers inside the address space (INDBUF not at 0), the
store facts `pi_validate` passes on (well-formed, the arena standing for it, its strings, every handle of the maps
decoding), a name bound, the declaration area standing for `ds`. -/
def ArgsOK (x : Args) : Prop :=
  PaIndRes.ArgsOK (rx x) ∧ 0 < x.ib.toNat ∧ x.ib.toNat + 8 * x.IW.length < 2 ^ 64 ∧
    x.lb.toNat + 8 * x.LW.length < 2 ^ 64 ∧ x.rb.toNat + 8 * x.RW.length < 2 ^ 64 ∧
    x.ob.toNat + 8 * x.OW.length < 2 ^ 64 ∧
    x.p.st.WF2 ∧ ArenaOK2 x.p.st x.us ∧ ConLecheX86.F2.Prove.F1.PvRecs.StrOK x.p.st x.us ∧
    ConLecheX86.Prove.F1.PiValidate.HandlesOK x.p ∧
    0 < x.p.names.size ∧ DeclsOK x.ds x.d ∧ x.d.bb.toNat + 8 * x.d.bcap < 2 ^ 64

/-- The memory of the call (state block `S`, LREC at `lr`) with the buffers' words `IW LW RW OW` and the area `d`. -/
def Cells (x : Args) (S lr : BitVec 64) (d : DeclImg) (IW LW RW OW : List (BitVec 64)) : SepProp :=
  IdCells S x.m ∗ DeclCells S d ∗ (lr ↦₆₄* x.LR) ∗ ((S + 824#64) ↦₆₄ x.ob) ∗
    ((S + 832#64) ↦₆₄ (x.ob + BitVec.ofNat 64 (8 * x.OW.length))) ∗ (x.ob ↦₆₄* OW) ∗ (x.ib ↦₆₄* IW) ∗
    (x.lb ↦₆₄* LW) ∗ (x.rb ↦₆₄* RW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us)

/-- The result: the model's `declOfH` of the inductive record succeeds with `dh`, the area stands for `ds.push dh`,
its places and capacities unchanged (`PaDecl.DeclStep`'s shape). -/
def IndStep (x : Args) (d' : DeclImg) : Prop :=
  ∃ dh, declOfH x.p (.ind x.tys x.cts x.rcs) = .ok dh ∧ DeclsOK (x.ds.push dh) d' ∧
    d'.db = x.d.db ∧ d'.cap = x.d.cap ∧ d'.bb = x.d.bb ∧ d'.bcap = x.d.bcap

/-- The buffers' words after a run: the same lengths. -/
def BufsKept (x : Args) (IW LW RW OW : List (BitVec 64)) : Prop :=
  IW.length = x.IW.length ∧ LW.length = x.LW.length ∧ RW.length = x.RW.length ∧ OW.length = x.OW.length

variable [XHost]

/-- The access facts: the state block and the declaration area written, the maps read, LREC read, the buffers
written, the arena read. -/
def AccOK (x : Args) (S lr : BitVec 64) : Prop :=
  DeclAcc S x.d ∧ RdOK x.m.nm.base (4 * x.m.cap) ∧ RdOK x.m.ex.base (4 * x.m.cap) ∧ RdOK lr 96 ∧
    WrOK x.ib (8 * x.IW.length) ∧ WrOK x.lb (8 * x.LW.length) ∧ WrOK x.rb (8 * x.RW.length) ∧
    WrOK x.ob (8 * x.OW.length) ∧ RdOK x.B (4 * x.us.length)

/-- **The contract of `pa_ind`.** -/
def indC : Contract Args where
  pre x t := Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec x.d x.IW x.LW x.RW x.OW
  args x t := ArgsOK x ∧ t.regs.r15.toBitVec = x.B
  post x t _ := ∃∗ d' : DeclImg, ∃∗ IW : List (BitVec 64), ∃∗ LW : List (BitVec 64), ∃∗ RW : List (BitVec 64),
    ∃∗ OW : List (BitVec 64), ⌜IndStep x d' ∧ BufsKept x IW LW RW OW⌝ ∗
      Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec d' IW LW RW OW
  ends _ t a s := GiveUpAt t a s
  acc x t := AccOK x t.regs.r14.toBitVec t.regs.rdi.toBitVec

end ConLecheX86.F2.Prove.F1.PaInd
