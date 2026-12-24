import ConLecheX86.Prove.Walk.LiftGoC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.LiftGo

open ConLecheX86.Prove.Walk

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area. -/
structure LS (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  ws : List (BitVec 64)

variable [XHost]

/-- What every ghost state reached from the entry `x` keeps: the images stand for the store, the store grew from
`x.st`, the image grew from `x.img`, the area keeps its length, the memo invariant at the NEW store, the stamps, the
other kinds' live slots. -/
structure LS.OK {V : Tables} (x : LiftArgs V) (S : BitVec 64) (ls : LS V) : Prop where
  img : StoreImgOK ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc S ls.vi
  grow : Grow x.img ls.img
  ext : Ext x.st ls.st
  len : ls.ws.length = aWords
  memo : MemoOK (LiftP x.amount ls.st) liftKind x.gen ls.ws
  stamps : StampsLe x.gen ls.ws
  live : ∀ k, k < 16 → k ≠ liftKind → LiveFrom k x.gen x.ws x.gen ls.ws

/-- The entry's ghost state. -/
def LS.ofArgs {V : Tables} (x : LiftArgs V) : LS V := ⟨x.st, x.img, x.vi, x.ws⟩

/-- The visit's key and slot address (the text's `rdx` and `rcx` at `lift_go__miss`). -/
def keyOf (t : MachineData) : BitVec 64 := liftKey t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat

def slotIx (t : MachineData) : Nat := kslot liftKind (slotOf (keyOf t))

/-- The visited handle and cursor. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat
abbrev cOf (t : MachineData) : Nat := t.regs.rsi.toBitVec.toNat

end ConLecheX86.Prove.Walk.LiftGo
