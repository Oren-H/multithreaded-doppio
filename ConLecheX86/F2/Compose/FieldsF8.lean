import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.Prove.Kept.LmGetC
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtTyPut
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Kept

/-- **F8's fields**: each function's contract at its pinned text. -/
structure AllF8 (code ro : Program) (V : Views) : Prop where
  kr_fresh : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.kr_fresh k →
    ConLecheX86.F2.Prove.Kept.Fresh.freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")
  res_walk : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.res_walk k →
    ConLecheX86.F2.Prove.Kept.Fresh.resWalkC.Meets 0 (Kraken.Labels.label! "res_walk")
  kr_type_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_type_get k →
    ConLecheX86.F2.Prove.Kept.TypeGet.typeGetC.Meets 0 (Kraken.Labels.label! "kr_type_get")
  kr_type_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_type_put k →
    ConLecheX86.F2.Prove.Kept.TypePut.typePutCJ.Meets 48 (Kraken.Labels.label! "kr_type_put")
  kr_x_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_x_get k →
    XGet.xGetC.Meets 0 (Kraken.Labels.label! "kr_x_get")
  kr_x_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.kr_x_put k →
    ConLecheX86.F2.Prove.Kept.XPut.xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put")
  kr_wcore_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_wcore_get k →
    ConLecheX86.F2.Prove.Kept.WcoreGet.wcoreGetC.Meets 16 (Kraken.Labels.label! "kr_wcore_get")
  kr_wcore_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.kr_wcore_put k →
    ConLecheX86.F2.Prove.Kept.WcorePut.wcorePutC.Meets 48 (Kraken.Labels.label! "kr_wcore_put")
  lm_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lm_get k →
    LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")
  lm_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lm_put k →
    LmPut.lmPutC.Meets 0 (Kraken.Labels.label! "lm_put")
  pm_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.pm_get k →
    PmGet.pmGetC.Meets 0 (Kraken.Labels.label! "pm_get")
  pm_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.pm_put k →
    ConLecheX86.F2.Prove.Kept.PmPut.pmPutC.Meets 48 (Kraken.Labels.label! "pm_put")
  kr_ctty_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_get k →
    (halfGetC false).Meets 0 (Kraken.Labels.label! "kr_ctty_get")
  kr_ctval_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_get k →
    (halfGetC true).Meets 0 (Kraken.Labels.label! "kr_ctval_get")
  kr_ctty_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_put k →
    (ConLecheX86.F2.Prove.Kept.CtPut.ctPutC 0).Meets 48 (Kraken.Labels.label! "kr_ctty_put")
  kr_ctval_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_put k →
    (ConLecheX86.F2.Prove.Kept.CtPut.ctPutC 4).Meets 48 (Kraken.Labels.label! "kr_ctval_put")
  leqv_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.leqv_get k →
    leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get")
  leqv_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.leqv_put k →
    leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put")
  rule_get : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.rule_get k →
    ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get")
  rule_put : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.rule_put k →
    ConLecheX86.F2.Prove.Kept.rulePutC.Meets 0 (Kraken.Labels.label! "rule_put")
  walk_wrap : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
    ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")

end ConLecheX86.F2.Compose
