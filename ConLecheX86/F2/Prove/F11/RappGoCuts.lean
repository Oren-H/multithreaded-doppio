import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.F2.Prove.F11.WalkArena
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import X86WP.Loop.Check
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area. -/
structure GS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)

/-- The entry's ghost state. -/
def GS.ofA {V : Tables2} (x : PA V) : GS V := ⟨x.st, x.img, x.vi, x.ws⟩

/-- The ghost values of a nested call of the walk made from the ghost state `g`. -/
def PA.sub {V : Tables2} (x : PA V) (g : GS V) : PA V :=
  ⟨g.st, g.img, g.vi, x.names, x.us, x.n, g.ws, x.wbase, x.gen, x.lim⟩

/-- What every ghost state reached from the entry `x` keeps. -/
structure GS.OK {V : Tables2} (x : PA V) (S : BitVec 64) (g : GS V) : Prop where
  img : StoreImgOK2 g.st g.img
  vok : V.ok g.st g.img g.vi
  vacc : V.acc S g.vi
  grow : Grow2 x.img g.img
  ext : Ext x.st g.st
  len : g.ws.length = aWords
  memo : MemoOK (RappP x.names x.us x.n g.st) rappKind x.gen g.ws
  stamps : StampsLe x.gen g.ws
  live : ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws x.gen g.ws

/-- The visited handle. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat

/-- The byte offset of the visit's slot in the T14 area (kind 11, key `h`). -/
def slotJ (t : MachineData) : Nat := 16 * kslot rappKind (slotOf t.regs.rdi.toBitVec)

/-- The address of the visit's slot. -/
def slotA {V : Tables2} (x : PA V) (t : MachineData) : BitVec 64 := x.wbase + BitVec.ofNat 64 (slotJ t)

variable [XHost]

/-- The entry's facts every cut carries (registers of the entry `t` only). -/
structure Base {V : Tables2} (dm dd : Nat) (x : PA V) (t : MachineData) : Prop where
  entry : PEntry dm dd x t
  h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32
  hd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  acc : PAcc x t
  stk : StackOK dd t
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  guard : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  dd64 : dd < 2 ^ 64

/-- The registers at a cut `n` bytes below the entry's stack pointer. -/
def Frame {V : Tables2} (dm dd : Nat) (x : PA V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧ Kraken.X64.SysV.SavedRegs t s ∧
    s.df = false ∧ Kept t s ∧ Base dm dd x t

/-- The store, the other tables, the walk words and the names of a ghost state (the contract's `PCells`). -/
abbrev GCells {V : Tables2} (x : PA V) (t : MachineData) (g : GS V) : SepProp :=
  PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x g.img g.vi g.ws

/-- The memory with nothing pushed (the entry's ghost state). -/
def Mem0 {V : Tables2} (dd : Nat) (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    (GCells x t (GS.ofA x) ∗ R)

/-- The memory of a compound frame: the return cell, h, the slot address, the scratch word (two u32 regions),
the callees' return cell and reservation, the ghost state's cells, the caller's frame. -/
def Mem3 {V : Tables2} (dd : Nat) (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) (g : GS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotA x t) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 4 ∗
    memRegion (t.regs.rsp.toBitVec - 20#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ (GCells x t g ∗ R)

/-- The node a two-child node's tag names. -/
def binK (tag : Nat) : Handle → Handle → NodeE :=
  if tag = 5 then NodeE.app else if tag = 6 then NodeE.lam else NodeE.forallE

/-- The cuts. -/
inductive Cut (V : Tables2)
  | entry
  | const (c u : Handle)
  | memo (v : NodeE)
  | miss (v : NodeE)
  | app (a b : Handle)
  | bin (tag : Nat) (a b : Handle) (g : GS V)
  | lett (ty v b : Handle)
  | proj (sn : Handle) (i : Nat) (e : Handle)
  | put (r : Nat) (g : GS V)

/-- A node the memo arm takes: app, lam, pi, let, proj. -/
def Compound : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

def BinRun {V : Tables2} (x : PA V) (h : Nat) (tag : Nat) (a b : Handle) (g : GS V) : Prop :=
  g.st = x.st ∧ a < h ∧ b < h ∧ (tag = 5 ∨ tag = 6 ∨ tag = 7) ∧
    x.st.viewE? h = some (binK tag a b) ∧
    ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n h x.st = ConLecheX86.F2.Prove.F11.Replace.desc2 (ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n) (binK tag) a b x.st

def cuts (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "ib_replace_apps_go" | .const .. => "ib_replace_apps_go__const"
    | .memo .. => "ib_replace_apps_go__memo" | .miss .. => "ib_replace_apps_go__miss"
    | .app .. => "ib_replace_apps_go__app" | .bin .. => "ib_replace_apps_go__bin"
    | .lett .. => "ib_replace_apps_go__let" | .proj .. => "ib_replace_apps_go__proj"
    | .put .. => "ib_replace_apps_go__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rgoC V dm dd).args x t.noMem ∧
        (rgoC V dm dd).acc x t.noMem ∧ StackOK dd t ∧ dd < 2 ^ 64
    | .const c u => fun s => Frame dm dd x t 0 s ∧ s.regs.rdi = t.regs.rdi ∧
        x.st.viewE? (hOf t) = some (.const c u)
    | .memo v => fun s => Frame dm dd x t 0 s ∧ s.regs.rdi = t.regs.rdi ∧ x.st.viewE? (hOf t) = some v ∧
        Compound v ∧ s.regs.rax.toBitVec.setWidth 8 = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v))
    | .miss v => fun s => Frame dm dd x t 0 s ∧ s.regs.rdi = t.regs.rdi ∧ x.st.viewE? (hOf t) = some v ∧
        Compound v ∧ s.regs.rax.toBitVec.setWidth 8 = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) ∧
        s.regs.rcx.toBitVec = slotA x t
    | .app a b => fun s => Frame dm dd x t 24 s ∧ s.regs.rdi = t.regs.rdi ∧
        x.st.viewE? (hOf t) = some (.app a b)
    | .bin tag a b g => fun s => Frame dm dd x t 24 s ∧ s.regs.rdi = t.regs.rdi ∧ BinRun x (hOf t) tag a b g ∧
        GS.OK x t.regs.r14.toBitVec g
    | .lett ty v b => fun s => Frame dm dd x t 24 s ∧ s.regs.rdi = t.regs.rdi ∧
        x.st.viewE? (hOf t) = some (.letE ty v b)
    | .proj sn i e => fun s => Frame dm dd x t 24 s ∧ s.regs.rdi = t.regs.rdi ∧
        x.st.viewE? (hOf t) = some (.proj sn i e)
    | .put r g => fun s => Frame dm dd x t 24 s ∧
        ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n (hOf t) x.st = some (r, g.st) ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
        GS.OK x t.regs.r14.toBitVec g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((rgoC V dm dd).pre x t.noMem ∗ R))
    | .const .. | .memo .. | .miss .. => fun _ => SepProp.Satisfies (Mem0 dd x R ra t)
    | .app .. | .lett .. | .proj .. => fun _ => SepProp.Satisfies (Mem3 dd x R ra t (GS.ofA x))
    | .bin _ _ _ g | .put _ g => fun _ => SepProp.Satisfies (Mem3 dd x R ra t g)
  meas
    | .entry => fun _ => 20 | .const .. => fun _ => 19 | .memo .. => fun _ => 19 | .miss .. => fun _ => 18
    | .app .. => fun _ => 17 | .bin .. => fun _ => 16 | .lett .. => fun _ => 16 | .proj .. => fun _ => 16
    | .put .. => fun _ => 1

/-- **What the regions assume**, at the reservations the frames pass (each from the theorem's hypotheses by
`Contract.Meets.mono_room` once the guard gave `48 + dm ≤ dd`). -/
structure Callees (V : Tables2) (dm dd : Nat) : Prop where
  keep : TablesKeep2 V
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  go : 48 + dm ≤ dd → (rgoC V dm (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "ib_replace_apps_go")
  app : 48 + dm ≤ dd → MkApp.mkAppC2.Meets (dd - 32) (Kraken.Labels.label! "st_mk_app")
  lam : 48 + dm ≤ dd → ConLecheX86.F2.Prove.Store.mkLamC.Meets (dd - 32) (Kraken.Labels.label! "st_mk_lam")
  pi : 48 + dm ≤ dd → ConLecheX86.F2.Prove.Store.mkPiC.Meets (dd - 32) (Kraken.Labels.label! "st_mk_pi")
  letE : 48 + dm ≤ dd → (mkLetVC V).Meets (dd - 32) (Kraken.Labels.label! "st_mk_let")
  proj : 48 + dm ≤ dd → (mkProjVC V).Meets (dd - 32) (Kraken.Labels.label! "st_mk_proj")
  ph16 : 48 + dm ≤ dd → phC.Meets (dd - 16) (Kraken.Labels.label! "ib_ph_app")
  cs16 : 48 + dm ≤ dd → (csC V).Meets (dd - 16) (Kraken.Labels.label! "ib_canon_sub")
  ph32 : 48 + dm ≤ dd → phC.Meets (dd - 32) (Kraken.Labels.label! "ib_ph_app")
  cs32 : 48 + dm ≤ dd → (csC V).Meets (dd - 32) (Kraken.Labels.label! "ib_canon_sub")

/-- The callees at the frames' reservations, from the theorem's hypotheses. -/
theorem Callees.of {V : Tables2} {dm dd : Nat} (hc : RappCallees V dm)
    (hph : phC.Meets 0 (Kraken.Labels.label! "ib_ph_app"))
    (hcs : (csC V).Meets (dm + 16) (Kraken.Labels.label! "ib_canon_sub")) (hb : RappBelow V dm dd)
    (hdd : dd < 2 ^ 64) : Callees V dm dd where
  keep := hc.keep
  decl := hc.decl
  go h := hb (dd - 32) (by omega)
  app _ := hc.app.mono_room (Nat.zero_le _) (by omega)
  lam _ := hc.lam.mono_room (Nat.zero_le _) (by omega)
  pi _ := hc.pi.mono_room (Nat.zero_le _) (by omega)
  letE h := hc.letE.mono_room (by omega) (by omega)
  proj h := hc.proj.mono_room (by omega) (by omega)
  ph16 _ := hph.mono_room (Nat.zero_le _) (by omega)
  cs16 h := hcs.mono_room (by omega) (by omega)
  ph32 _ := hph.mono_room (Nat.zero_le _) (by omega)
  cs32 h := hcs.mono_room (by omega) (by omega)

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem rgoC_pre (V : Tables2) (dm dd : Nat) (x : PA V) (t : MachineData) :
    (rgoC V dm dd).pre x t.noMem =
      PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.ws := rfl

#xcuts ConLecheX86.F2.Prove.F11.RappsCode.code ["ib_replace_apps_go", "ib_replace_apps_go__const", "ib_replace_apps_go__memo",
  "ib_replace_apps_go__miss", "ib_replace_apps_go__app", "ib_replace_apps_go__bin", "ib_replace_apps_go__let",
  "ib_replace_apps_go__proj", "ib_replace_apps_go__put"]

end ConLecheX86.F2.Prove.F11.Rapp.GoM
