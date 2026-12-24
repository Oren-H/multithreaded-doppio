import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.Prove.F5c.ILPGoEntry
import ConLecheX86.Prove.F5c.ILPGoApp
import ConLecheX86.Prove.F5c.ILPGoLet
import ConLecheX86.Prove.F5c.ILPGoConst
import ConLecheX86.Prove.F5c.ILPGoOut
import ConLecheX86.Prove.F5c.CtyAt
import ConLecheX86.Prove.F5c.CvalAt
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtTyPut
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86.F2.Prove.F5c.CvalCode
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Prove.F5c.CtyAt
import ConLecheX86.F2.Prove.F5c.CvalAt
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.Hand.Lx.Sim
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
import ConLecheX86.F2.Prove.Kept.CtPut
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
import ConLecheX86.F2.Prove.F5c.CvalAtText
import ConLecheX86.F2.Prove.F5c.CtyAtText
import ConLecheX86.Hand.Lx.EnvFindPText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Fill.StepF5
open_if_ns ConLecheX86.Compose

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open_if_ns ConLecheX86.F2.Prove.F5c

theorem fill_inst_lparams
    (h_ilp : ∀ [XHost] {T : Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.inst_lparams k →
      ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    ∀ [XHost] {T : Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.inst_lparams k →
      ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  fun hk cal => h_ilp hk cal

/-- **LX's clause does not read the store's R set**: `LxRes`, by `LxOK.res`. -/
theorem lx_res : ConLecheX86.Hand.Lx.CtAtX.LxRes :=
  fun R hwf h => ConLecheX86.Hand.Lx.LxOK.res R hwf h

theorem fill_const_ty_at (hres : ConLecheX86.F2.Prove.F5c.CtAt.Facts.ILPRes) :
    ∀ [XHost] {T : Tables2} {k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.const_ty_at k →
      ConLecheX86.Hand.Lx.CtAtX.CtCalleesX T →
      (ConLecheX86.Hand.Lx.CtAtX.ctyAtCX T).Meets 0 (Kraken.Labels.label! "const_ty_at") :=
  fun hk cal => ConLecheX86.F2.Prove.F5c.CtAt.const_ty_at_meets_of_res hk cal hres lx_res

theorem fill_const_val_at (hres : ConLecheX86.F2.Prove.F5c.CtAt.Facts.ILPRes) :
    ∀ [XHost] {T : Tables2} {k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.const_val_at k →
      ConLecheX86.Hand.Lx.CtAtX.CtCalleesX T →
      (ConLecheX86.Hand.Lx.CtAtX.cvalAtCX T).Meets 0 (Kraken.Labels.label! "const_val_at") :=
  fun hk cal => ConLecheX86.F2.Prove.F5c.CtAt.const_val_at_meets_of_res hk cal hres lx_res

variable [XHost]

/-- **The bundle `const_ty_at` and `const_val_at` take with the level memo, out of the fields**: the two
half-readers and the two putters from `AllF8`, `env_find` at `envFindPC` from its placement
(`ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p`), and `inst_lparams_x`'s contract `ilpXC` as given. Eight call
edges are closed here: `const_ty_at → env_find, inst_lparams_x, kr_ctty_get, kr_ctty_put` and
`const_val_at → env_find, inst_lparams_x, kr_ctval_get, kr_ctval_put`. -/
theorem ctCallees_of_fields {code ro : Program} {V : ConLecheX86.F2.Compose.Views}
    [ConLecheX86.Compose.HostOf code ro]
    (B : ConLecheX86.F2.Compose.AllF8 code ro V)
    {T : Tables2}
    (h_ilpx : (ConLecheX86.Hand.Lx.ilpXC T).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    {k_find k_ctty_get k_ctval_get k_ctty_put k_ctval_put : Nat}
    (h_find : XInfixAt ConLecheX86.Text.F2.fn.env_find k_find)
    (h_ctty_get : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_get k_ctty_get)
    (h_ctval_get : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_get k_ctval_get)
    (h_ctty_put : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_put k_ctty_put)
    (h_ctval_put : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_put k_ctval_put) :
    ConLecheX86.Hand.Lx.CtAtX.CtCalleesX T where
  ctyGet := B.kr_ctty_get h_ctty_get
  cvalGet := B.kr_ctval_get h_ctval_get
  find := ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p h_find
  ilp := h_ilpx
  ctyPut := B.kr_ctty_put h_ctty_put
  cvalPut := B.kr_ctval_put h_ctval_put

end ConLecheX86.F2.Compose.Fill.StepF5
