import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.LmPutC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (FArgs freshC fCells freshStore FreshWords NameOK)
open ConLecheX86.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.XPut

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
def Post (x : Args) (st' : Store) (img' : StoreImg) : Prop :=
  match XImg.xslot x.e x.f with
  | none => st' = x.fx.st ∧ img' = x.fx.img
  | some _ =>
    if nres x.fx.img.ws x.h then
      freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK st' img' ∧ FreshWords x.fx.st x.fx.img img'
    else st' = x.fx.st ∧ img' = x.fx.img

/-- The X-map after, from the image after: the write when the memo has a slot and the key's bit is clear in the
image after (the code tests the bit again after `kr_fresh`). -/
def xAfter (x : Args) (img' : StoreImg) : XImg :=
  match XImg.xslot x.e x.f with
  | none => x.t
  | some k => if nres img'.ws x.h then x.t else x.t.putK k x.h x.v

/-- T15 after, from the image after: `lm_put`'s write of the value word `q` under the memo `sid = k` when the memo has a slot, the key's bit is still set after `kr_fresh`, and an overlay is in use
(`S_OVL_N != 0`, `fx.ovl`); else unchanged. -/
def lAfter (x : Args) (img' : StoreImg) : LImg :=
  match XImg.xslot x.e x.f with
  | none => x.l
  | some k => if nres img'.ws x.h = true ∧ x.fx.ovl ≠ 0#64 then x.l.put k x.h x.q else x.l

variable [XHost]

end ConLecheX86.Prove.Kept.XPut
