import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.Prove.Kept.XPutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Kept.CtPut
import ConLecheX86.Prove.Kept.T12View

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (FArgs freshC fCells freshStore FreshWords NameOK)
open ConLecheX86.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Kept.CtPut (frame48)
open ConLecheX86.Prove.Exit (GiveUpAt kept_trans)

namespace ConLecheX86.Prove.Kept.WcorePut

/-- The ghost values of a call: `kr_fresh`'s, the X-map image, the tower, the key, the value. -/
structure Args where
  fx : FArgs
  t : XImg
  e : Bool
  /-- The key, as a `Nat` (`fx.h` is a `Handle`). -/
  h : Nat
  v : Nat
  l : LImg

/-- The ghost of the tail call in the eager tower: `kr_x_put` with the whnfCore memo (2). The value register
`rdx` is `movl %esi, %edx`, the zero extension of `esi`, so the callee's `q` is determined by `v` and is not a
ghost of this call. -/
def Args.xp (x : Args) : XPut.Args :=
  ⟨x.fx, x.t, true, x.h, 2, x.v, x.l, BitVec.ofNat 64 x.v⟩

/-- The store and image after. Eager: `kr_x_put`'s. Plain: as `kr_type_put`, with the high half. -/
def Post (x : Args) (st' : Store) (img' : StoreImg) : Prop :=
  if x.e then XPut.Post x.xp st' img'
  else if nres x.fx.img.ws x.h then
    ∃ img1, freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK st' img1 ∧ FreshWords x.fx.st x.fx.img img1 ∧
      img' = (if nres img1.ws x.h then img1 else { img1 with ws := putT2 img1.ws x.h x.v })
  else st' = x.fx.st ∧ img' = { x.fx.img with ws := putT2 x.fx.img.ws x.h x.v }

/-- The X-map after: `kr_x_put`'s in the eager tower, unchanged in the plain one. -/
def tAfter (x : Args) (img' : StoreImg) : XImg :=
  if x.e then XPut.xAfter x.xp img' else x.t

def lAfter (x : Args) (img' : StoreImg) : LImg :=
  if x.e then XPut.lAfter x.xp img'
  else if nres img'.ws x.h = true ∧ x.fx.ovl ≠ 0#64 then x.l.put 7 x.h (BitVec.ofNat 64 x.v) else x.l

variable [XHost]

def wcorePutC : Contract Args where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64) ∗
    (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗
      (LCells t.regs.r14.toBitVec x.l ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h + 2 < x.fx.img.ws.length ∧
    x.fx.img.ws.length ≤ 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧ XOK x.t ∧ LOK x.l
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg, ⌜Post x st' img'⌝ ∗
    (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
      (XCells t.regs.r14.toBitVec (tAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        (LCells t.regs.r14.toBitVec (lAfter x img') ∗
          ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen))))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 48#64) ∧ WrOK x.t.mbase (8 * x.t.slots.length) ∧
    WrOK x.t.rbase (8 * x.t.recs.length) ∧ WrOK x.l.base (8 * x.l.ws.length)

end ConLecheX86.Prove.Kept.WcorePut
