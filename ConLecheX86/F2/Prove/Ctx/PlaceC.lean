import ConLecheX86.F2.Prove.Ctx.PlaceTab
import ConLecheX86.F2.Prove.Lvl.Nf.Call
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Walk.AbsModel

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc)

namespace ConLecheX86.F2.Prove.Ctx

/-- The ghost values of a call of `ctx_place`: the term; the state block and the arena; the store with its image; the open context and its words; the table's words; the stack's limit and
the bytes that are needed. -/
structure PlaceArgs where
  e : Nat
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg2
  opened : List Handle
  lows : List Nat
  top : BitVec 64
  low : BitVec 32
  ws : List (BitVec 32)
  first : BitVec 32
  left : BitVec 32
  ser : BitVec 64
  sers : List (BitVec 64)
  tab : List (BitVec 64)
  lim : BitVec 64
  room : Nat

/-- The table's words at the return. -/
structure PlaceRes where
  ser : BitVec 64
  sers : List (BitVec 64)
  tab : List (BitVec 64)

variable [XHost]

/-- **The contract of `ctx_place`.** -/
def ctxPlaceP : Proc PlaceArgs PlaceRes where
  need x := x.room
  mem x := X86WP.Heap.pointsToWords32 x.B x.img.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceCells x.S x.first x.left x.ser x.sers x.tab
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.e ∧ StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.e).isSome ∧ fvCut x.st x.e = false ∧
    CtxTab x.st x.opened x.lows x.top x.ws ∧ CtxPlaces x.opened x.img.us ∧ PlaceTab x.st x.opened x.ser x.sers x.tab ∧
    WrOK x.S 4096 ∧ RdOK x.B (4 * x.img.us.length) ∧ RdOK (x.S + 277872640#64) (4 * 262144) ∧ PlaceAcc x.S ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 ≤ x.room + x.lim.toNat)
  res x y t s := PlaceTab x.st x.opened y.ser y.sers y.tab ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    (s.regs.rax.toBitVec.toNat = 4294967295 ∨
      s.regs.rax.toBitVec.toNat < 65536 ∧ (s.regs.rax.toBitVec.toNat < x.opened.length → Stands x.st x.opened x.e s.regs.rax.toBitVec.toNat))
  out x y := X86WP.Heap.pointsToWords32 x.B x.img.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceCells x.S x.first x.left y.ser y.sers y.tab

end ConLecheX86.F2.Prove.Ctx
