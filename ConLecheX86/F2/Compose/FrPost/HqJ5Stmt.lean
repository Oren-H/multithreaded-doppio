import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Compose.FrPost.Assemble
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.FrMainPinJ5
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F10.FrMainPureC16
import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelInit
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.FrontGrows
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ FrontPureJ)

namespace ConLecheX86.F2.Compose.FrPost.HqJ5
open_if_ns ConLecheX86.Compose.FrPost.HqJ5
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable {L2 : ConLecheX86.Model.Lim2}

section Model
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse
open_if_ns ConLecheX86.F2.Model

end Model

variable [XHost]

/-- The capped contract's ghost and return, at any tables and reader capacity. -/
abbrev XA (T : F2.Prove.F10.BiInit.BiTabs) (c : Nat) (H : F2.Prove.F10.Prep.HoistSpec) : Type :=
  F2.Prove.F10.FrMainC16.Args T (ConLecheX86.F2.Prove.F1.PgView.lineFc c) H

abbrev XO (T : F2.Prove.F10.BiInit.BiTabs) (c : Nat) (H : F2.Prove.F10.Prep.HoistSpec) : Type :=
  F2.Prove.F10.FrMainC16.Out T (ConLecheX86.F2.Prove.F1.PgView.lineFc c) H

abbrev PF {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H) : Prop :=
  postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)

/-- **The front's records at the junction**: the records the order names (`Assemble.rsTop`'s value). -/
def rsJ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (g : XO T c H) : List ConLecheX86.Model.DeclH :=
  (ConLecheX86.Prove.F10.Prep.ofOrder (g.p1.decls ++ g.p3.decls) g.ord).toList

/-- The prelude's bytes, as the views at a call hold them. -/
abbrev preB3 : ByteArray := ⟨⟨ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3⟩⟩

/-- **The ghost's entry facts the eight read**, at the call's map (each is `rfl` or one lemma at
`FrMainBlockJ5.xgJ5 a`): bi_init's run from the empty store of the map's capacity over the pinned table, the call's
input, the entry image's stack-limit word and DECL capacity, ORDER's base. -/
structure XgJS {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) : Prop where
  st : x.bi.st = ConLecheX86.Model.Store.empty2 (F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit
  H0 : x.bi.H0 = ConLecheX86.Model.Builtin.emptyH
  fl0 : x.bi.fl0 = []
  mws : x.bi.mws = ConLecheX86.Model.Builtin.biSteps
  bs : x.bi.bs = ConLecheX86.Model.Builtin.biStrs
  inB : x.inB = ConLecheX86.Check.bytesOf a.b
  slim : (x.wi : ConLecheX86.Prove.F1.PgView.LImg).c.slim =
    Wof a + BitVec.ofNat 64 (ConLecheX86.Model.Layout.W_STACK_LO + ConLecheX86.Model.Layout.C_STACK_SLACK)
  dcap : (x.wi : ConLecheX86.Prove.F1.PgView.LImg).d.cap = (F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl
  ob : x.o.ob = Wof a + BitVec.ofNat 64 (F2.Prove.F9.ClCheck.ELM.mapOf a).order

/-! ## The eight statements -/

/-- **1. `front_pure` over the map** (`Pure.front_pure` with `AccW M`). -/
def FrontPureMS : Prop :=
  ∀ (M : LMap) (O : F2.Prove.F9.IfaceWhole.Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
    {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) (S B : BitVec 64)
    (σ : F2.Prove.F9.IfaceWhole.St L2)
    {all : Array ConLecheX86.Model.DeclH} {ord : List Nat} {d : ConLecheX86.Prove.F1.Decl.DeclImg}
    {ob : BitVec 64},
    σ.rs.store.WF →
    ConLecheX86.Prove.F1.Decl.DeclsOK all d →
    d.bb.toNat + 8 * d.bw.length < 2 ^ 64 →
    d.db.toNat + 8 * d.dw.length < 2 ^ 64 →
    (∀ r ∈ all.toList, (σ.rs.store.decD r).isSome) →
    (∀ c ∈ ord, c < all.size) →
    (∀ c ∈ ord, c < 2 ^ 32) →
    ord.length < 2 ^ 32 →
    ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → ConLecheX86.Prove.F1.Decl.DeclAcc S d →
    RdOK ob (4 * ord.length) →
    ConLecheX86.Prove.F9.Decl.DeclShape d ∧ (ord.map (BitVec.ofNat 32)).length < 2 ^ 32 ∧
      ConLecheX86.Prove.F9.Decl.RecsV (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L) d
        (ord.map (BitVec.ofNat 32)) (ConLecheX86.Prove.F10.Prep.ofOrder all ord).toList ∧
      (∀ r ∈ (ConLecheX86.Prove.F10.Prep.ofOrder all ord).toList,
        (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L).Live σ r) ∧
      ConLecheX86.Prove.F9.Decl.AccD (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L) S B d ∧
      RdOK ob (4 * (ord.map (BitVec.ofNat 32)).length)

/-- **2. `AccW` over the call's map from the call** (`Assemble.accW_of_call`). -/
def AccWJS (code ro : _root_.Kraken.X64.Program) (k0 k1 : Nat) : Prop :=
  ∀ a, FrCallJ code ro k0 k1 a →
    ConLecheX86.Prove.F9.IfaceWholeM.AccW (F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (Wof a)
      (F2.Prove.F9.ClCheck.ELM.B a)

def LoJS (code ro : _root_.Kraken.X64.Program) (k0 k1 : Nat) : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    FrCallJ code ro k0 k1 a → XgJS a x → PF a x g →
    (F2.Prove.F9.ClCheck.ELM.lo a).toNat + ConLecheX86.Model.Layout.C_STACK_SLACK ≤
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).c.slim.toNat

/-- **4. ORDER's read access over the call's map** (`Assemble.ob_top`): ORDER is `4 * cDecl` bytes at the map's
`order` inside the work region, and the order has at most DECL's capacity of entries. -/
def ObJS (code ro : _root_.Kraken.X64.Program) (k0 k1 : Nat) : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    FrCallJ code ro k0 k1 a → XgJS a x → PF a x g →
    RdOK x.o.ob (4 * g.ord.length)

/-- **6. DECL does not wrap at the return**. -/
def HdbJS : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    PF a x g →
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.db.toNat +
      8 * (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.dw.length < 2 ^ 64

/-- **7. The order's entries fit 32 bits**. -/
def Hord32JS : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    PF a x g → ∀ c ∈ g.ord, c < 2 ^ 32

/-- **8. The order's length fits 32 bits**. -/
def Hlen32JS : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    PF a x g → g.ord.length < 2 ^ 32

/-! ## The composition -/

end ConLecheX86.F2.Compose.FrPost.HqJ5
