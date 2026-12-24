import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Compose.Fill.PartF5
import ConLecheX86.F2.Compose.Fill.StepF5
import ConLecheX86.F2.Compose.Values.Inf3
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86.F2.Prove.F5c.CvalCode
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.CtTyPut
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Nat.NatNode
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
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftGoCuts
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store (Tables2)
open ConLecheX86.Prove.F5
open_if_ns ConLecheX86.F2.Prove.F5
open ConLecheX86.Prove.F5c
open_if_ns ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

theorem allF5_of (code ro : Program) (V : ConLecheX86.F2.Compose.Views)
    (hmk : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code) (hfar : ConLecheX86.Text.Version37.fn.st_app_far <:+: code) (hlow : ConLecheX86.Text.Version37.fn.inst_low <:+: code)
    (h_ilp : ∀ [XHost] {T : Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k →
      ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hres : ConLecheX86.F2.Prove.F5c.CtAt.Facts.ILPRes) :
    ConLecheX86.F2.Compose.AllF5 code ro V where
  spine_len := fun hk => Fill.PartF5.f5_spine_len hk
  spine_fill := fun hk => Fill.PartF5.f5_spine_fill hk
  wscoped := fun hk hwr => Fill.PartF5.f5_wscoped hk hwr
  has_loose_bvar := fun hk => Fill.PartF5.f5_has_loose_bvar hk
  has_loose_bvar_in := fun hk => Fill.PartF5.f5_has_loose_bvar_in hk
  mk_app_n := fun hk hT hdg =>
    (HostOf.placed (ro := ro) hmk).elim fun _ hg =>
      haveI := (HostOf.placed (ro := ro) hfar).elim fun _ hf => (HostOf.placed (ro := ro) hlow).elim fun _ hl => F2.Prove.Store.MkApp.farOK_of_place hf hl
      Fill.PartF5.f5_mk_app_n hk hT hdg (F2.Prove.Store.MkApp.st_mk_app_meets_f2 hg)
  inst_lparams := fun hk cal => Fill.StepF5.fill_inst_lparams h_ilp hk cal
  const_ty_at := fun hk cal => Fill.StepF5.fill_const_ty_at hres hk cal
  const_val_at := fun hk cal => Fill.StepF5.fill_const_val_at hres hk cal

theorem allF5_of_c3 (ro : Program) (V : ConLecheX86.F2.Compose.Views)
    (h_ilp : ∀ [XHost] {T : Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k →
      ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hres : ConLecheX86.F2.Prove.F5c.CtAt.Facts.ILPRes) :
    ConLecheX86.F2.Compose.AllF5 ConLecheX86.Text.Version37.code ro V :=
  allF5_of _ ro V ConLecheX86.F2.Compose.Values.Inf3.inf3_st_mk_app_ir3 ConLecheX86.F2.Compose.Placed3.inf3_st_app_far ConLecheX86.F2.Compose.Placed3.inf3_inst_low h_ilp hres

end ConLecheX86.F2.Compose
