import ConLecheX86.Prove.F9.PinListSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.F2.Prove.F9.PinList

open_if_ns ConLecheX86.Prove.F9.PinList

/-- The ghost values of a call. -/
structure LArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg2
  hs : List (BitVec 32)
  d : DeclImg
  o : Nat
  r0 : Nat
  n : Nat
  block : List CInfoH
  blk : List ConstantInfo
  pins : List ConstantInfo
  lo : BitVec 64
  lim : BitVec 64

/-- The memory of a call. -/
def LCells (x : LArgs) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ DeclCells x.S x.d ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

variable [XHost]

def pinListC : Contract LArgs where
  pre x t := LCells x t.regs.rsp.toBitVec
  args x t :=
    t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rdi.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * x.o) ∧
    t.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * recBase x.r0) ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 x.n ∧
    StoreImgOK2 x.st x.img ∧ PinsOK x.st x.hs ∧
    BlockAt x.d.bw x.d.top x.o x.block ∧ x.block.mapM x.st.decCI = some x.blk ∧
    recsG gH x.r0 x.n = some x.pins ∧
    x.d.top ≤ x.d.bw.length ∧ x.d.bw.length < 2 ^ 58 ∧ x.n < 2 ^ 16 ∧
    x.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + 48 ≤ x.lim.toNat
  post x t _ := LCells x t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = if pinListOk x.blk x.pins then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := X86WP.RdOK x.B (4 * x.img.us.length) ∧ X86WP.RdOK (x.S + 1112#64) 8 ∧
    X86WP.RdOK x.d.bb (8 * x.d.bw.length) ∧ X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    X86WP.RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! The definitions above, as `rfl` lemmas for the modules that import this one. -/

omit [XHost] in
theorem lcells_def (x : LArgs) (rsp : BitVec 64) : LCells x rsp =
    (StoreCells2 x.B x.S x.img ∗ DeclCells x.S x.d ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs ∗
      memRegion x.lo (rsp.toNat - x.lo.toNat)) := rfl

theorem pinListC_pre (x : LArgs) (t : MachineData) : pinListC.pre x t = LCells x t.regs.rsp.toBitVec := rfl

end ConLecheX86.F2.Prove.F9.PinList
