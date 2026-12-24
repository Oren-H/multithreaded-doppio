import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.Hand.Kept.DoorCells
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link
open ConLecheX86.Hand.Kept.WkTab

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

structure RunPw (pw pw' : PW) : Prop where
  top : pw'.top = pw.top
  mark : pw'.nst.wk.mark = pw.nst.wk.mark ∨ pw'.nst.wk.mark = 3#64

theorem RunPw.of_fix {pw pw' : PW} (h : pw'.fixN = pw.fixN) : RunPw pw pw' := ⟨PW.topN h, Or.inl (PW.markN h)⟩

variable [XHost]

def gnRunC (V : Tables2) (m dd : Nat) : Contract (GnArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    CxCellsB t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)
  args x t := (ctxGnC V m dd).args x t ∧ t.regs.rsi.toBitVec = 0#64 ∧ Wn.NumGeom t.regs.r14.toBitVec
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ pw' : PW, ∃∗ c' : BitVec 64,
    ⌜clGoF2 x.d x.vs t.regs.rdi.toBitVec.toNat 0 x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ RunPw x.pw pw' ∧ PwOK st' x.opened pw'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      CxCellsB t.regs.r14.toBitVec x.lim gen' x.wbase ws' x.low x.cw pw' ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c'))
  ends _ t a s := GiveUpAt t a s
  acc := (ctxGnC V m dd).acc

end ConLecheX86.F2.Prove.Walk
