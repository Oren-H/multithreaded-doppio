import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.WnAnyPlace
import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.F2.Prove.Walk.WnPut
import ConLecheX86.F2.Prove.Walk.GoMOut
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN.Was
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ WkInv Place IsPlace Says put_says Bnd FitsQ Shut0 OldOK NumCells keyN slotN nPut wnWords wnSlots oWn)
open ConLecheX86.Hand.Kept.WkTab (WkAcc)

def MarkLaw (mark _lim : BitVec 64) (m : MemN) : SepProp := ⌜m.nst.wk.mark = mark⌝

theorem markLaw_put (mark lim : BitVec 64) (m : MemN) (p : Place) (e d : Nat) (res : BitVec 32) : MarkLaw mark lim (m.put p e d res) = MarkLaw mark lim m := by
  unfold MarkLaw MemN.put NumSt.put; cases p <;> rfl

def WalkCells {V : Tables2} (s14 : BitVec 64) (x : GoMArgs V) (_ : BitVec 32) (ws : MemN) : SepProp :=
  StateCells s14 x.lim x.top x.k ∗ OldPart s14 x.wbase ws ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim ws

def WalkCellsM {V : Tables2} (s14 : BitVec 64) (x : GoMArgs V) (gen : BitVec 32) (ws : MemN) : SepProp := WalkCells s14 x gen ws

variable [XHost]

def goMC (V : Tables2) (dm : Nat) (memo : Bool) (dd : Nat) : Contract (GoMArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCellsM t.regs.r14.toBitVec x x.gen x.ws
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧
    x.k ≤ x.vs.length ∧ (memo = true → KOK x.vs.length x.k) ∧ (memo = true → True) ∧
    4 * x.vs.length ≤ x.top.toNat ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    t.regs.rbp.toBitVec.toNat < satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    (memo = true → x.mi = true) ∧ (x.mi = true → MemoInv x.r x.q x.args x.vs.length x.st x.gen x.ws) ∧
    StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    (memo = true → t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat x.gen.toNat) ∧
    FitsQ x.r x.vs.length x.k x.b x.q t.regs.rbp.toBitVec.toNat x.E ∧ Shut0 x.st x.args x.vs.length x.b
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : MemN,
    ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoInv x.r x.q x.args x.vs.length st' x.gen ws' ∧ StampsLe x.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCellsM t.regs.r14.toBitVec x x.gen ws')
  res _ _ _ := True
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords) ∧
    WkAcc t.regs.r14.toBitVec

def goRC (V : Tables2) (dm dd : Nat) : Contract (GoMArgs V) :=
  { goMC V dm true dd with args := fun x t => (goMC V dm true dd).args x t ∧ dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat }

/-- The walk at every reservation below `dd` (the induction hypothesis of the proof). -/
def GoBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (goRC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_was_n")

def GoQBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (goRC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_was_n")

def placeW {V : Tables2} (_ : GoMArgs V) (t : MachineData) : Place := .own (Wn.slotW (t.regs.rbp.toBitVec <<< 32 + t.regs.rdi.toBitVec))

end ConLecheX86.F2.Prove.Walk.GoN.Was
