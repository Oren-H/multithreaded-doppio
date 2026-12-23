import ConLecheX86.Compose.FrPost.FrameJ
import ConLecheX86.Prove.F9.ClCheckJoinAssemble
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import AsmRead
import ConLecheX86Text.F9A2
import ConLecheX86Text.G6b1
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F10.PrepCuts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Values.PartFrSideM
import ConLecheX86.Prove.F10.FrMainCC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut FrontGhost TopModel)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)

namespace ConLecheX86.Compose.FrPost.PostJ

variable {code ro : Program} [XHost]

section
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16 ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs BiCells HRel boolW)
open ConLecheX86.Prove.F10.Prep (HoistSpec ofOrder)
open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Prove.F10.FrMainC16

/-- **The capped post's pure block** at one return ghost `g`, with `r14 = S`,
`r15 = B`, written with that file's own opens. -/
def postFactsJ {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8))
    (x : Args T F H) (g : Out T F H) (S B : BitVec 64) : Prop :=
  runSteps x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
      startM g.rN.st = .ok g.p0 ∧ streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧
      startM g.p1.st = .ok g.p2 ∧ streamM room g.p2 (splitLines (bytesU x.inB)) = .ok g.p3 ∧
      prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
      (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
      ImgOK g.p3 g.img g.ids ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
      StoreAcc B S g.img ∧ T.V.acc S g.vi ∧
      IdAcc g.ids ∧ (F.view g.p1.decls).acc S g.wi ∧ HRel g.rN.H g.hs ∧
      H.acc S g.hi ∧ F.keep x.wi g.wi ∧
      (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧
      ConLecheX86.Prove.F10.BiInit.Geom x.bi.img g.img

def postCellsJ {T : BiTabs} {F : RestFam} {H : HoistSpec} (preB : List (BitVec 8))
    (x : Args T F H) (g : Out T F H) (S B : BitVec 64) : SepProp :=
  BiCells T B S g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) x.bi.ws x.bi.bs ∗
    (IdCells S g.ids ∗ (DeclCells S (F.d g.wi) ∗ F.cells S g.wi)) ∗
    Fixed preB x S ∗ ((S + 1104#64) ↦₆₄ 6#64) ∗
    (ConLecheX86.Prove.F10.Prep.OrderCells S
        ⟨x.o.ob, g.ord.length, g.ord.map (BitVec.ofNat 32) ++ x.o.cells.drop g.ord.length⟩ ∗
      H.cells S g.hi) ∗
    (((S + 1416#64) ↦₆₄ x.pa) ∗ ((S + 1424#64) ↦₆₄ x.pl) ∗
      ((S + 848#64) ↦₆₄ 0#64) ∗ ((S + 856#64) ↦₆₄ 0#64))

theorem frMainC16_post_eq {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room)
    (preB : List (BitVec 8)) (x : Args T F H) (t s : MachineData) :
    (frMainC T F room H preB).post x t s =
      ∃∗ g, ⌜postFactsJ room preB x g t.regs.r14.toBitVec t.regs.r15.toBitVec⌝ ∗
        postCellsJ preB x g t.regs.r14.toBitVec t.regs.r15.toBitVec :=
  rfl

end

/-- **The call's premises of `hpost`** at the capped map, as one proposition (the twin of
`FrPost.FrCall`, with `ELM.ElOK` for `EL.ElOK`). -/
def FrCallJ (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : Prop :=
  ConLecheX86.Prove.F9.ClCheck.ELM.ElOK a ∧ BootOK a ∧ SliceOk a.inp a.b.size ∧
    SliceOk a.pins a.pb.size ∧ SliceOk a.work a.wlen ∧ a.b.size < 2 ^ 64 ∧ a.pb.size < 2 ^ 64 ∧
    GrantAcc code ro k0 k1 a

def FrontPureJ (M : CallArgs → TopModel) (a : CallArgs) (q : FrontGhost (M a).I) : Prop :=
  (M a).I.P.front a.b a.pb = .ok (q.σ0, q.rs) ∧ ConLecheX86.Prove.F9.Decl.DeclShape q.d ∧
    q.os.length < 2 ^ 32 ∧ ConLecheX86.Prove.F9.Decl.RecsV (M a).I q.d q.os q.rs ∧
    (∀ r ∈ q.rs, (M a).I.Live q.σ0 r) ∧
    (M a).I.LoOK q.g0 (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ∧
    ConLecheX86.Prove.F9.Decl.AccD (M a).I (Wof a) (ConLecheX86.Prove.F9.ClCheck.ELM.B a) q.d ∧
    X86WP.RdOK q.ob (4 * q.os.length)

def CellsHalfJ (M : CallArgs → TopModel)
    {T : ConLecheX86.Prove.F10.BiInit.BiTabs} {F : ConLecheX86.Prove.F1.PgView.RestFam}
    {H : ConLecheX86.Prove.F10.Prep.HoistSpec} (preB : List (BitVec 8))
    (a : CallArgs) (x : ConLecheX86.Prove.F10.FrMainC16.Args T F H)
    (g : ConLecheX86.Prove.F10.FrMainC16.Out T F H) (q : FrontGhost (M a).I) : Prop :=
  postCellsJ preB x g (Wof a) (ConLecheX86.Prove.F9.ClCheck.ELM.B a) ∗ FrameJ.FrFJ a ⊢
    (ConLecheX86.Prove.F9.Decl.Cells (M a).I (Wof a) (ConLecheX86.Prove.F9.ClCheck.ELM.B a) q.d q.σ0 q.g0 ∗
      ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) ∗ anyHeap

end ConLecheX86.Compose.FrPost.PostJ
