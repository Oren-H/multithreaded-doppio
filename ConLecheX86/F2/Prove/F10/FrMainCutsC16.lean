import ConLecheX86.F2.Prove.F10.FrMainPureC16
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.Prove.F10.FrMainCutsC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.F2.Prove.F10.ResetIds (frResetC)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec nflag KeyFlags)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

/-- The ghost of the key cut: the table run's state, the two first parse states, the images after the
prelude's parse, the H slots. -/
structure G1 (T : BiTabs) (F : RestFam) where
  rN : BiSt
  p0 : PState
  p1 : PState
  img : StoreImg2
  vi : T.V.Img
  ids : IdImg
  wi : F.Img
  hs : List (BitVec 32)

/-- The ghost of the parsed cut: as `G1`, with the two parse states of the input, the images after its parse,
the prelude's keys. -/
structure G3 (T : BiTabs) (F : RestFam) where
  rN : BiSt
  p0 : PState
  p1 : PState
  p2 : PState
  p3 : PState
  img : StoreImg2
  vi : T.V.Img
  ids : IdImg
  wi : F.Img
  hs : List (BitVec 32)
  keys : List Handle
  tabs : ConLecheX86.Prove.F1.Rn.TabImg

/-- The parse state's image of a ghost. -/
abbrev G1.q {T : BiTabs} {F : RestFam} [XHost] (g : G1 T F) : PImg (frV T) (F.view #[]) := ⟨g.img, g.vi, g.ids, g.wi⟩
abbrev G3.q {T : BiTabs} {F : RestFam} [XHost] (g : G3 T F) : PImg (frV T) (F.view g.p1.decls) :=
  ⟨g.img, g.vi, g.ids, g.wi⟩

variable [XHost]

/-- The cells at a cut (`S` = r14, `B` = r15): the store and its tables, the H area and the two bool words, the
table, the id maps, DECL / BLOCK and the reader's rest, the read cells, `S_DECL_IN0` (`w`), ORDER, the hoist
area, the pin words, the renumbering's three tables (`tb`), the line reader's own memory. -/
def body {T : BiTabs} {F : RestFam} {H : HoistSpec} (preB : List (BitVec 8)) (x : Args T F H) (B S : BitVec 64)
    (img : StoreImg2) (vi : T.V.Img) (hs : List (BitVec 32)) (bt bf : BitVec 64) (ids : IdImg) (wi : F.Img)
    (w : BitVec 64) (tb : ConLecheX86.Prove.F1.Rn.TabImg) : SepProp :=
  BiCells T B S img vi hs bt bf x.bi.ws x.bi.bs ∗
    (IdCells S ids ∗ (DeclCells S (F.d wi) ∗ F.cells S wi)) ∗
    Fixed preB x S ∗ ((S + 1104#64) ↦₆₄ w) ∗
    (OrderCells S x.o ∗ H.cells S x.hi) ∗
    (((S + 1416#64) ↦₆₄ x.pa) ∗ ((S + 1424#64) ↦₆₄ x.pl) ∗ ((S + 848#64) ↦₆₄ x.c0) ∗ ((S + 856#64) ↦₆₄ x.d0)) ∗
    ConLecheX86.Prove.F1.Rn.TabCells S tb ∗ ConLecheX86.F2.Prove.F1.PsLines2.RdMem S

/-- What every inner cut knows: the frame, the saved registers, the constants of the call. -/
def Com {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8)) (x : Args T F H)
    (D : Nat) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  StackAt D (s.regs.rsp.toBitVec - 8#64) ∧ RdOK (s.regs.rsp.toBitVec + 8#64) 8 ∧
  (frMainC T F room H preB).args x s ∧ (frMainC T F room H preB).acc x s ∧ D + 16 < 2 ^ 64

/-- The model's facts after the prelude's parse. -/
def M1 {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8)) (x : Args T F H)
    (B S : BitVec 64) (g : G1 T F) : Prop :=
  runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧ startMF2 g.rN.st = .ok g.p0 ∧
  ConLecheX86.F2.Prove.F1.Lines.streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧ POK (frV T) (F.view #[]) g.p1 g.q ∧
  PAcc (frV T) (F.view #[]) B S g.q ∧ HRel g.rN.H g.hs ∧ (F.d g.wi).n = 5 ∧ g.p1.decls.size = 5 ∧
  ConLecheX86.Prove.F10.FrMainC16.AllDecD g.p1 ∧ 1 ≤ g.p1.names.size ∧ F.keep x.wi g.wi ∧ ConLecheX86.F2.Prove.F10.BiInit.Geom x.bi.img g.img

/-- The model's facts after the input's parse (what `pr_prepare`'s call needs, the keys derived). -/
def M3 {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8)) (x : Args T F H)
    (B S : BitVec 64) (g : G3 T F) : Prop :=
  runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧ startMF2 g.rN.st = .ok g.p0 ∧
  ConLecheX86.F2.Prove.F1.Lines.streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧ startMF2 g.p1.st = .ok g.p2 ∧
  InputM room g.p2 (splitLines (bytesU x.inB)) g.p3 ∧ POK (frV T) (F.view g.p1.decls) g.p3 g.q ∧
  PAcc (frV T) (F.view g.p1.decls) B S g.q ∧ HRel g.rN.H g.hs ∧ g.p1.decls.size = 5 ∧
  keysH g.p1.decls.toList = .ok g.keys ∧ KeyFlags g.img.us g.keys g.p3.decls ∧ F.keep x.wi g.wi ∧
  (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧ ConLecheX86.F2.Prove.F10.BiInit.Geom x.bi.img g.img

inductive Cut (T : BiTabs) (F : RestFam)
  | entry
  | key (g : G1 T F)
  | flag (g : G1 T F)
  | parsed (g : G3 T F)

def cuts {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8)) (D : Nat)
    (x : Args T F H) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T F) where
  lab
    | .entry => "fr_main"
    | .key _ => "fr_main__key"
    | .flag _ => "fr_main__flag"
    | .parsed _ => "fr_main__parsed"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frMainC T F room H preB).args x s ∧
        (frMainC T F room H preB).acc x s ∧ StackAt (D + 16) s.regs.rsp.toBitVec
    | .key g => fun s => Com room preB x D t s ∧ M1 room preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g ∧
        s.regs.rax.toBitVec = (F.d g.wi).db + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) ∧
        s.regs.rcx.toBitVec.toNat < 5 ∧
        (∀ j < s.regs.rcx.toBitVec.toNat, nflag g.img.us (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) j) = j + 1) ∧
        ∀ j (hj : j < g.p1.decls.size), j < s.regs.rcx.toBitVec.toNat → KeyOK g.p1.decls[j]
    | .flag g => fun s => Com room preB x D t s ∧ M1 room preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g ∧
        s.regs.rax.toBitVec = (F.d g.wi).db + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) ∧
        s.regs.rcx.toBitVec.toNat < 5 ∧
        (∀ j < s.regs.rcx.toBitVec.toNat, nflag g.img.us (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) j) = j + 1) ∧
        ∀ j (hj : j < g.p1.decls.size), j ≤ s.regs.rcx.toBitVec.toNat → KeyOK g.p1.decls[j]
    | .parsed g => fun s => Com room preB x D t s ∧ M3 room preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (D + 16)) (D + 16) ∗
        ((frMainC T F room H preB).pre x t.noMem ∗ R))
    | .key g => fun s => SepProp.Satisfies (ConLecheX86.Prove.F10.FrMainC16.fr ra s.regs.rsp.toBitVec D
        (body preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) g.ids g.wi x.i0
          ConLecheX86.F2.Prove.F1.Rn.zeroTabs ∗ R))
    | .flag g => fun s => SepProp.Satisfies (ConLecheX86.Prove.F10.FrMainC16.fr ra s.regs.rsp.toBitVec D
        (body preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) g.ids g.wi x.i0
          ConLecheX86.F2.Prove.F1.Rn.zeroTabs ∗ R))
    | .parsed g => fun s => SepProp.Satisfies (ConLecheX86.Prove.F10.FrMainC16.fr ra s.regs.rsp.toBitVec D
        (body preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) g.ids g.wi 5#64 g.tabs ∗ R))
  meas
    | .entry => fun _ => 2 ^ 100
    | .key _ => fun s => 2 * (100 - s.regs.rcx.toBitVec.toNat) + 1
    | .flag _ => fun s => 2 * (100 - s.regs.rcx.toBitVec.toNat)
    | .parsed _ => fun _ => 0

theorem frMainC_pre {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {preB : List (BitVec 8)}
    (x : Args T F H) (t : MachineData) :
    (frMainC T F room H preB).pre x t =
      body preB x t.regs.r15.toBitVec t.regs.r14.toBitVec x.bi.img x.bi.vi x.bi.hs x.bi.bt x.bi.bf x.ids x.wi x.i0
        ConLecheX86.F2.Prove.F1.Rn.zeroTabs :=
  rfl

end ConLecheX86.F2.Prove.F10.FrMainC16
