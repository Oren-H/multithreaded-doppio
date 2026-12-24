import ConLecheX86.F2.Prove.Ctx.PlaceLaw
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Lvl.Nf.Call
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Walk.AbsModel

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Second)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc)

namespace ConLecheX86.F2.Prove.Ctx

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
  c : NumSt
  Q : BitVec 64 → BitVec 32 → Prop

/-- The table's words at the return. -/
structure PlaceRes where
  ser : BitVec 64
  sers : List (BitVec 64)
  tab : List (BitVec 64)
  w : WkSt

def PlaceArgs.res0 (x : PlaceArgs) : PlaceRes := ⟨x.ser, x.sers, x.tab, x.c.wk⟩

structure Tabs (x : PlaceArgs) (y : PlaceRes) : Prop where
  tab : PlaceTab x.st x.opened y.ser y.sers y.tab
  ok : WkOK x.c.num y.w
  inv : Second x.Q y.w
  mark : y.w.mark = x.c.wk.mark

def PlaceSays (x : PlaceArgs) : Prop := ∀ e r, e < 2 ^ 32 → (x.Q (keyP e 65534 x.c.num) r ↔ ∃ q, r.toNat = q + 1 ∧ q < 65536 ∧ Part x.st x.opened e q)

variable [XHost]

/-- **The contract of `ctx_place`.** -/
def ctxPlaceP : Proc PlaceArgs PlaceRes where
  need x := x.room
  mem x := X86WP.Heap.pointsToWords32 x.B x.img.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceFl x.S x.lim x.first x.left x.ser x.sers x.tab ∗ NumCells x.S x.c
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.e ∧ StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.e).isSome ∧ fvCut x.st x.e = false ∧
    CtxTab x.st x.opened x.lows x.top x.ws ∧ CtxPlaces x.opened x.img.us ∧ Tabs x x.res0 ∧
    WrOK x.S 4096 ∧ RdOK x.B (4 * x.img.us.length) ∧ RdOK (x.S + 277872640#64) (4 * 262144) ∧ PlaceAcc x.S ∧ WkAcc x.S ∧ NumOK x.c ∧ 1 ≤ x.c.num ∧ PlaceSays x ∧ 24 ≤ x.room ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 56 ≤ x.room + x.lim.toNat)
  res x y t s := Tabs x y ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    (s.regs.rax.toBitVec.toNat = 4294967295 ∨
      s.regs.rax.toBitVec.toNat < 65536 ∧ (s.regs.rax.toBitVec.toNat < x.opened.length → Stands x.st x.opened x.e s.regs.rax.toBitVec.toNat))
  out x y := X86WP.Heap.pointsToWords32 x.B x.img.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceFl x.S x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells x.S (setWk x.c y.w)

end ConLecheX86.F2.Prove.Ctx
