import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappPolicy
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.WalkArena
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import X86WP.Loop.Check

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rapp.GoM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rapp

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area. -/
structure GS (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  ws : List (BitVec 64)

/-- The entry's ghost state. -/
def GS.ofA {V : Tables} (x : PA V) : GS V := ⟨x.st, x.img, x.vi, x.ws⟩

/-- What every ghost state reached from the entry `x` keeps. -/
structure GS.OK {V : Tables} (x : PA V) (S : BitVec 64) (g : GS V) : Prop where
  img : StoreImgOK g.st g.img
  vok : V.ok g.st g.img g.vi
  vacc : V.acc S g.vi
  grow : Grow x.img g.img
  ext : Ext x.st g.st
  len : g.ws.length = aWords
  memo : MemoOK (RappP x.names x.us x.n g.st) rappKind x.gen g.ws
  stamps : StampsLe x.gen g.ws
  live : ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws x.gen g.ws

/-- The visited handle. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat

variable [XHost]

/-- The entry's facts every cut carries (registers of the entry `t` only). -/
structure Base {V : Tables} (dm dd : Nat) (x : PA V) (t : MachineData) : Prop where
  entry : PEntry dm dd x t
  h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32
  hd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  acc : PAcc x t
  stk : StackOK dd t
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  guard : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  dd64 : dd < 2 ^ 64

/-- The store, the other tables, the walk words and the names of a ghost state (the contract's `PCells`). -/
abbrev GCells {V : Tables} (x : PA V) (t : MachineData) (g : GS V) : SepProp :=
  PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x g.img g.vi g.ws

/-- The memory with nothing pushed (the entry's ghost state). -/
def Mem0 {V : Tables} (dd : Nat) (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    (GCells x t (GS.ofA x) ∗ R)

/-- The cuts. -/
inductive Cut (V : Tables)
  | entry
  | const (c u : Handle)
  | memo (v : NodeE)
  | miss (v : NodeE)
  | app (a b : Handle)
  | bin (tag : Nat) (a b : Handle) (g : GS V)
  | lett (ty v b : Handle)
  | proj (sn : Handle) (i : Nat) (e : Handle)
  | put (r : Nat) (g : GS V)

#xcuts RappsCode.code ["ib_replace_apps_go", "ib_replace_apps_go__const", "ib_replace_apps_go__memo",
  "ib_replace_apps_go__miss", "ib_replace_apps_go__app", "ib_replace_apps_go__bin", "ib_replace_apps_go__let",
  "ib_replace_apps_go__proj", "ib_replace_apps_go__put"]

end ConLecheX86.Prove.F11.Rapp.GoM
