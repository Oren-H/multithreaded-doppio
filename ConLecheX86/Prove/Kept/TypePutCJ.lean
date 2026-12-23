import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.XPutC
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (FArgs freshC fCells freshStore FreshWords NameOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.TypePut

open ConLecheX86.Prove.Kept

structure ArgsJ where
  fx : FArgs
  xt : XImg
  e : Bool
  /-- The key, as a `Nat` (`fx.h` is a `Handle`: `omega` reads no fact typed at it). -/
  h : Nat
  v : Nat
  l : LImg

/-- The ghost values the eager tail jump hands to `kr_x_put`: the memo is `KX_INFER = 3` (`b5`'s
`movl $3, %esi`) and the value register is the zero-extended `v` (`b5`'s `movl %esi, %edx`). -/
def xargs (x : ArgsJ) : XPut.Args :=
  ⟨x.fx, x.xt, x.e, x.h, 3, x.v, x.l, BitVec.ofNat 64 x.v⟩

/-- **The store and image after**. Eager: `kr_x_put`'s, by its own `Post` at `xargs`. Plain: the R bit clear,
the low half of word `h + 2` becomes `v`; set, `kr_fresh` first and the write only if the bit is clear
afterwards. -/
def PostJ (x : ArgsJ) (st' : Store) (img' : StoreImg) : Prop :=
  if x.e then XPut.Post (xargs x) st' img'
  else if nres x.fx.img.ws x.h then
    ∃ img1, freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK st' img1 ∧
      FreshWords x.fx.st x.fx.img img1 ∧
      img' = (if nres img1.ws x.h then img1 else { img1 with ws := putT1 img1.ws x.h x.v })
  else st' = x.fx.st ∧ img' = { x.fx.img with ws := putT1 x.fx.img.ws x.h x.v }

/-- **The X-map after**: `kr_x_put`'s on the eager path, unchanged on the plain one (the plain path writes the
arena, never a record). -/
def xAfterJ (x : ArgsJ) (img' : StoreImg) : XImg :=
  if x.e then XPut.xAfter (xargs x) img' else x.xt

/-- **T15 after**: `kr_x_put`'s on the eager path; on the plain path the phase write under `sid = 6` when the R
bit is still set after `kr_fresh` and an overlay is in use (`x.fx.ovl ≠ 0`, the word `fCells` already owns), else
unchanged. The value is `BitVec.ofNat 64 x.v`, the whole `rdx` `lm_put` stores after `b4`'s `movl %esi, %edx`
zero-extends. -/
def lAfterJ (x : ArgsJ) (img' : StoreImg) : LImg :=
  if x.e then XPut.lAfter (xargs x) img'
  else if nres img'.ws x.h = true ∧ x.fx.ovl ≠ 0#64 then x.l.put 6 x.h (BitVec.ofNat 64 x.v) else x.l

/-- The cells the joined `kr_type_put` reads and writes, in `xPutC`'s own order so the eager hand-over lines up:
the arena's (`fCells`, which carries `S_OVL_N` at `S + 536` as `x.fx.ovl`), the X-map, the tower byte, and T15
with the generation `u32` at `S + 528`. -/
def cellsJ (B S : BitVec 64) (x : ArgsJ) (xt : XImg) (img : StoreImg) (l : LImg) (rsp : BitVec 64) : SepProp :=
  fCells B S x.fx img (rsp - 32#64) ∗
    (XCells S xt ∗ TowerCell S x.e ∗ (LCells S l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 l.gen)))

variable [XHost]

def typePutCJ : Contract ArgsJ where
  pre x t := cellsJ t.regs.r15.toBitVec t.regs.r14.toBitVec x x.xt x.fx.img x.l t.regs.rsp.toBitVec
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h + 2 < x.fx.img.ws.length ∧
    x.fx.img.ws.length ≤ 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧
    XOK x.xt ∧ LOK x.l
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg, ⌜PostJ x st' img'⌝ ∗
    cellsJ t.regs.r15.toBitVec t.regs.r14.toBitVec x (xAfterJ x img') img' (lAfterJ x img') t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 48#64) ∧ WrOK x.xt.mbase (8 * x.xt.slots.length) ∧
    WrOK x.xt.rbase (8 * x.xt.recs.length) ∧ WrOK x.l.base (8 * x.l.ws.length)

end ConLecheX86.Prove.Kept.TypePut
