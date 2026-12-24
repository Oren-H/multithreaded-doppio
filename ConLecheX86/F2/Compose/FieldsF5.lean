import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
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
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Tables2

open Kraken.X64

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Prove.Store (Tables2)
open ConLecheX86.Prove.F5
open ConLecheX86.Prove.F5c

/-- **F5's fields**: each function's contract at its pinned text. -/
structure AllF5 (code ro : Program) (V : Views) : Prop where
  spine_len : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.spine k →
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")
  spine_fill : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.spine k →
    ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill")
  wscoped : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.wscoped k →
    ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
    ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped")
  has_loose_bvar : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k →
    ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar")
  has_loose_bvar_in : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k →
    ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")
  mk_app_n : ∀ [XHost] [HostOf code ro] {T : Tables2} {dg k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k →
    ConLecheX86.Prove.Store.TablesKeep2 T → dg + 32 < 2 ^ 64 →
    (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n")
  inst_lparams : ∀ [XHost] [HostOf code ro] {T : Tables2} {dm k : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k →
    ConLecheX86.F2.Prove.F5c.Callees T dm →
    (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams")
  const_ty_at : ∀ [XHost] [HostOf code ro] {T : Tables2} {k : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.const_ty_at k →
    ConLecheX86.Hand.Lx.CtAtX.CtCalleesX T →
    (ConLecheX86.Hand.Lx.CtAtX.ctyAtCX T).Meets 0 (Kraken.Labels.label! "const_ty_at")
  /-- `const_val_at` with the level memo: placed, given its callees' bundle `CtCalleesX` (the one of
  `const_ty_at`), it meets `cvalAtCX`. Supplier `CtAt.const_val_at_meets`. -/
  const_val_at : ∀ [XHost] [HostOf code ro] {T : Tables2} {k : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.const_val_at k →
    ConLecheX86.Hand.Lx.CtAtX.CtCalleesX T →
    (ConLecheX86.Hand.Lx.CtAtX.cvalAtCX T).Meets 0 (Kraken.Labels.label! "const_val_at")

end ConLecheX86.F2.Compose
