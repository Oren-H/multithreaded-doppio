import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.XPutC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells FreshWords)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.XPut

/-- The ghost values of a call: `kr_fresh`'s, the X-map image, the tower, the key, the memo, the value. -/
structure Args where
  fx : FArgs
  t : XImg
  e : Bool
  /-- The key, as a `Nat` (`fx.h` is a `Handle`). -/
  h : Nat
  f : Nat
  v : Nat
  l : LImg
  /-- The whole value register `rdx` (`lm_put` stores the qword; `v` is its low half) -/
  q : BitVec 64

/-- The store and image after: unchanged when the memo has no slot in this tower or the key's bit is clear;
`kr_fresh`'s result when the bit is set. -/
def Post (x : Args) (st' : Store) (img' : StoreImg2) : Prop :=
  match XImg.xslot x.e x.f with
  | none => st' = x.fx.st ∧ img' = x.fx.img
  | some _ =>
    if ConLecheX86.F2.Prove.Kept.nres x.fx.img.us x.h then
      freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK2 st' img' ∧ FreshWords x.fx.st x.fx.img img'
    else st' = x.fx.st ∧ img' = x.fx.img

/-- The X-map after, from the image after: the write when the memo has a slot and the key's bit is clear in the
image after (the code tests the bit again after `kr_fresh`). -/
def xAfter (x : Args) (img' : StoreImg2) : XImg :=
  match XImg.xslot x.e x.f with
  | none => x.t
  | some k => if ConLecheX86.F2.Prove.Kept.nres img'.us x.h then x.t else x.t.putK k x.h x.v

/-- T15 after, from the image after: `lm_put`'s write of the value word `q` under the memo `sid = k` when the memo has a slot, the key's bit is still set after `kr_fresh`, and an overlay is in use
(`S_OVL_N != 0`, `fx.ovl`); else unchanged. -/
def lAfter (x : Args) (img' : StoreImg2) : LImg :=
  match XImg.xslot x.e x.f with
  | none => x.l
  | some k => if ConLecheX86.F2.Prove.Kept.nres img'.us x.h = true ∧ x.fx.ovl ≠ 0#64 then x.l.put k x.h x.q
    else x.l

variable [XHost]

def xPutC : Contract Args where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64) ∗
    (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗ (LCells t.regs.r14.toBitVec x.l ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h < x.fx.img.us.length ∧
    x.fx.img.us.length ≤ 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.f ∧
    t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧ XOK x.t ∧ LOK x.l ∧ t.regs.rdx.toBitVec = x.q
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜Post x st' img'⌝ ∗
    (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
      (XCells t.regs.r14.toBitVec (xAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        (LCells t.regs.r14.toBitVec (lAfter x img') ∗
          ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen))))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 48#64) ∧ WrOK x.t.mbase (8 * x.t.slots.length) ∧
    WrOK x.t.rbase (8 * x.t.recs.length) ∧ WrOK x.l.base (8 * x.l.ws.length)

theorem xPutC_pre (x : Args) (t : MachineData) :
    xPutC.pre x t = (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64) ∗
      (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗ (LCells t.regs.r14.toBitVec x.l ∗
        ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) := rfl

end ConLecheX86.F2.Prove.Kept.XPut
