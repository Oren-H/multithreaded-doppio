import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.SidePut
import ConLecheX86.Prove.Kept.TypePutCJ

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells FreshWords)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.TypePut

structure ArgsJ where
  fx : FArgs
  /-- The X-map image: the eager path tail-jumps to `kr_x_put`. -/
  xt : XImg
  e : Bool
  /-- The key, as a `Nat` (`fx.h` is a `Handle`: `omega` reads no fact typed at it). -/
  h : Nat
  v : Nat
  /-- T15, the phase memo: the phase path tail-jumps to `lm_put` with `sid = 6`. -/
  l : LImg
  m : SideImg

/-- The ghost values the eager tail jump hands to `kr_x_put`: the memo is `KX_INFER = 3` (`movl $3, %esi`) and the
value register is the zero-extended `v` (`movl %esi, %edx`). -/
def xargs (x : ArgsJ) : XPut.Args :=
  ⟨x.fx, x.xt, x.e, x.h, 3, x.v, x.l, BitVec.ofNat 64 x.v⟩

def wImg (x : ArgsJ) (img : StoreImg2) : StoreImg2 :=
  if smallU img.us x.h then img else { img with us := putT1 img.us x.h x.v }

/-- **The store and image after**. Eager: `kr_x_put`'s, by its own `Post` at `xargs`. Plain: the R bit clear, the
write `wImg`; set, `kr_fresh` first and the write only if the bit is clear afterwards. -/
def PostJ (x : ArgsJ) (st' : Store) (img' : StoreImg2) : Prop :=
  if x.e then XPut.Post (xargs x) st' img'
  else if nres x.fx.img.us x.h then
    ∃ img1, freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK2 st' img1 ∧
      FreshWords x.fx.st x.fx.img img1 ∧
      img' = (if nres img1.us x.h then img1 else wImg x img1)
  else st' = x.fx.st ∧ img' = wImg x x.fx.img

/-- **The X-map after**: `kr_x_put`'s on the eager path, unchanged on the plain one. -/
def xAfterJ (x : ArgsJ) (img' : StoreImg2) : XImg :=
  if x.e then XPut.xAfter (xargs x) img' else x.xt

/-- **T15 after**: `kr_x_put`'s on the eager path; on the plain path the phase write under `sid = 6` when the R
bit is still set after `kr_fresh` and an overlay is in use (`x.fx.ovl ≠ 0`, the word `fCells` already owns), else
unchanged. -/
def lAfterJ (x : ArgsJ) (img' : StoreImg2) : LImg :=
  if x.e then XPut.lAfter (xargs x) img'
  else if nres img'.us x.h = true ∧ x.fx.ovl ≠ 0#64 then x.l.put 6 x.h (BitVec.ofNat 64 x.v) else x.l

def mAfterJ (x : ArgsJ) (img' : StoreImg2) : SideImg :=
  if x.e then x.m else if nres img'.us x.h then x.m else if smallU img'.us x.h then sidePut x.m x.h x.v else x.m

def cellsJ (B S : BitVec 64) (x : ArgsJ) (xt : XImg) (img : StoreImg2) (l : LImg) (m : SideImg)
    (rsp : BitVec 64) : SepProp :=
  (fCells B S x.fx img (rsp - 32#64) ∗
    (XCells S xt ∗ TowerCell S x.e ∗ (LCells S l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 l.gen)))) ∗
    T1MCells S m

variable [XHost]

def typePutCJ : Contract ArgsJ where
  pre x t := cellsJ t.regs.r15.toBitVec t.regs.r14.toBitVec x x.xt x.fx.img x.l x.m t.regs.rsp.toBitVec
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h + 2 < x.fx.img.us.length ∧
    x.fx.img.us.length ≤ 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧
    XOK x.xt ∧ LOK x.l ∧ SideOK x.m
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜PostJ x st' img'⌝ ∗
    cellsJ t.regs.r15.toBitVec t.regs.r14.toBitVec x (xAfterJ x img') img' (lAfterJ x img') (mAfterJ x img')
      t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 48#64) ∧ WrOK x.xt.mbase (8 * x.xt.slots.length) ∧
    WrOK x.xt.rbase (8 * x.xt.recs.length) ∧ WrOK x.l.base (8 * x.l.ws.length) ∧
    WrOK x.m.base (8 * x.m.slots.length)

theorem typePutCJ_pre (x : ArgsJ) (t : MachineData) :
    typePutCJ.pre x t =
      cellsJ t.regs.r15.toBitVec t.regs.r14.toBitVec x x.xt x.fx.img x.l x.m t.regs.rsp.toBitVec := rfl

end ConLecheX86.F2.Prove.Kept.TypePut
