import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Lvl.Zww
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Lvl.ZwwMeets
import ConLecheX86.F2.Prove.Env.Base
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
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Lvl.ZwwMeetsText
import ConLecheX86.F2.Prove.Lvl.ZeronessMeetsText

open Kraken.X64

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

open Kraken.X64.Parser X86WP X86WP.Mech
open_if_ns ConLecheX86.Prove.Lvl
open_if_ns ConLecheX86.F2.Prove.Lvl

/-- **F4's fields**: each function's contract at its pinned text. -/
structure AllF4 (code ro : Program) (V : Views) : Prop where
  lvl_zeroness : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.lvl_zeroness k →
    ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")
  lvl_zero_where_zero : ∀ [XHost] [HostOf code ro] {k : Nat},
    XInfixAt ConLecheX86.Text.Version26.fn.lvl_zero_where_zero k →
    ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") →
    ConLecheX86.F2.Prove.Lvl.Zww.zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero")

theorem allF4_of (code ro : Program) (V : Views) : AllF4 code ro V where
  lvl_zeroness := fun hk => ConLecheX86.F2.Prove.Lvl.Zeroness.lvl_zeroness_meets hk
  lvl_zero_where_zero := fun hk hzn => ConLecheX86.F2.Prove.Lvl.Zww.lvl_zero_where_zero_meets hk hzn

end ConLecheX86.F2.Compose
