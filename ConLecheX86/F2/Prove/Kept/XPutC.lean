import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.LmPutC
import ConLecheX86.Prove.Kept.XGetC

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

/-! ## Every memo number: the put by the call's slot -/

/-- The record slot of a put: memo 4 of the plain tower has slot 6 outside a phase, none inside one (`XGet.slotN`). -/
def Args.sl (x : Args) : Option Nat := XGet.slotN x.e x.f x.fx.ovl.toNat

/-- `Post` by the call's slot. -/
def PostN (x : Args) (st' : Store) (img' : StoreImg2) : Prop :=
  match x.sl with
  | none => st' = x.fx.st ∧ img' = x.fx.img
  | some _ =>
    if ConLecheX86.F2.Prove.Kept.nres x.fx.img.us x.h then
      freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK2 st' img' ∧ FreshWords x.fx.st x.fx.img img'
    else st' = x.fx.st ∧ img' = x.fx.img

/-- `xAfter` by the call's slot. -/
def xAfterN (x : Args) (img' : StoreImg2) : XImg :=
  match x.sl with
  | none => x.t
  | some k => if ConLecheX86.F2.Prove.Kept.nres img'.us x.h then x.t else x.t.putK k x.h x.v

/-- `lAfter` by the call's slot. -/
def lAfterN (x : Args) (img' : StoreImg2) : LImg :=
  match x.sl with
  | none => x.l
  | some k => if ConLecheX86.F2.Prove.Kept.nres img'.us x.h = true ∧ x.fx.ovl ≠ 0#64 then x.l.put k x.h x.q
    else x.l

/-- Beside memo 4 of the plain tower the slot is the tower's. -/
theorem Args.sl_eq {x : Args} (h : ¬ (x.e = false ∧ x.f = 4)) : x.sl = XImg.xslot x.e x.f := by
  unfold Args.sl XGet.slotN; rw [if_neg h]

/-- Memo 4 of the plain tower. -/
theorem Args.sl_want {x : Args} (he : x.e = false) (hf : x.f = 4) : x.sl = if x.fx.ovl = 0#64 then some 6 else none := by
  unfold Args.sl XGet.slotN; rw [if_pos ⟨he, hf⟩]
  by_cases h : x.fx.ovl = 0#64
  · rw [if_pos h, if_pos (by rw [h]; rfl)]
  · have h1 : ¬ x.fx.ovl.toNat = 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
    rw [if_neg h, if_neg h1]

theorem postN_eq {x : Args} (h : ¬ (x.e = false ∧ x.f = 4)) : PostN x = Post x := by
  funext st' img'; unfold PostN Post; rw [Args.sl_eq h]

theorem xAfterN_eq {x : Args} (h : ¬ (x.e = false ∧ x.f = 4)) : xAfterN x = xAfter x := by
  funext img'; unfold xAfterN xAfter; rw [Args.sl_eq h]

theorem lAfterN_eq {x : Args} (h : ¬ (x.e = false ∧ x.f = 4)) : lAfterN x = lAfter x := by
  funext img'; unfold lAfterN lAfter; rw [Args.sl_eq h]

variable [XHost]

/-- **The contract of `kr_x_put` at every memo number** (reservation 72: in front of `kr_far_x`). -/
def xPutNC : Contract Args where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 56#64) ∗
    (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗ (LCells t.regs.r14.toBitVec x.l ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h < x.fx.img.us.length ∧
    x.fx.img.us.length ≤ 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.f ∧
    t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧ XOK x.t ∧ LOK x.l ∧ t.regs.rdx.toBitVec = x.q ∧
    x.fx.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜PostN x st' img'⌝ ∗
    (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 56#64) ∗
      (XCells t.regs.r14.toBitVec (xAfterN x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        (LCells t.regs.r14.toBitVec (lAfterN x img') ∗
          ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen))))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 72#64) ∧ WrOK x.t.mbase (8 * x.t.slots.length) ∧
    WrOK x.t.rbase (8 * x.t.recs.length) ∧ WrOK x.l.base (8 * x.l.ws.length)

def xPutC : Contract Args where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 56#64) ∗
    (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗ (LCells t.regs.r14.toBitVec x.l ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h < x.fx.img.us.length ∧
    x.fx.img.us.length ≤ 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.f ∧
    t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧ XOK x.t ∧ LOK x.l ∧ t.regs.rdx.toBitVec = x.q ∧
    x.fx.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat ∧ ¬ (x.e = false ∧ x.f = 4)
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜Post x st' img'⌝ ∗
    (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 56#64) ∗
      (XCells t.regs.r14.toBitVec (xAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        (LCells t.regs.r14.toBitVec (lAfter x img') ∗
          ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen))))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 72#64) ∧ WrOK x.t.mbase (8 * x.t.slots.length) ∧
    WrOK x.t.rbase (8 * x.t.recs.length) ∧ WrOK x.l.base (8 * x.l.ws.length)

theorem xPutC_pre (x : Args) (t : MachineData) :
    xPutC.pre x t = (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 56#64) ∗
      (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗ (LCells t.regs.r14.toBitVec x.l ∗
        ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) := rfl

end ConLecheX86.F2.Prove.Kept.XPut
