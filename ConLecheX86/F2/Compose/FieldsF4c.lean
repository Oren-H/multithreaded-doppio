import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Prove.Store (Tables2 mkVC2)
open ConLecheX86.F2.Prove.Store (mkLSuccVC mkLMaxVC mkLIMaxVC)
open ConLecheX86.Prove.Lvl
open_if_ns ConLecheX86.F2.Prove.Lvl

structure AllF4cLeq (code ro : Program) (V : Views) : Prop where
  /-- `lvl_leq_core`, relative to its six callees. -/
  lvl_leq_core : ∀ [XHost] [HostOf code ro] {T : Tables2} {k : Nat},
    XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k →
    (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
    (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC T).Meets 0 (Kraken.Labels.label! "lvl_subst_m") →
    (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC T).Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
    (mkLSuccVC T).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
    (mkLMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
    (mkLIMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
    (ConLecheX86.F2.Prove.Lvl.LvlC.splitC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT T)).Meets 0 (Kraken.Labels.label! "lvl_leq_split")
  /-- `lvl_leq`: the same six hypotheses, the conclusion at `leqC`. Its call to `lvl_leq_core` is a tail call
  inside the same text and inside the same proof, so it is not a hypothesis either. -/
  lvl_leq : ∀ [XHost] [HostOf code ro] {T : Tables2} {k : Nat},
    XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k →
    (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
    (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC T).Meets 0 (Kraken.Labels.label! "lvl_subst_m") →
    (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC T).Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
    (mkLSuccVC T).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
    (mkLMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
    (mkLIMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
    (ConLecheX86.F2.Prove.Lvl.LvlC.leqC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT T)).Meets 0 (Kraken.Labels.label! "lvl_leq")

theorem allF4cLeq (code ro : Program) (V : Views) : AllF4cLeq code ro V where
  lvl_leq_core := fun hk hsimp hsubst hzero hsucc hmax himax =>
    ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq hk hsimp hsubst hzero hsucc hmax himax
  lvl_leq := fun hk hsimp hsubst hzero hsucc hmax himax =>
    ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.leq_llq hk hsimp hsubst hzero hsucc hmax himax

end ConLecheX86.F2.Compose
