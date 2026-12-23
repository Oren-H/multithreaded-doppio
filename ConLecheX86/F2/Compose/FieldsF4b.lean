import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.EquivTop

open Kraken.X64

namespace ConLecheX86.F2.Compose

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Prove.Store (Tables2)
open ConLecheX86.Prove.Kept (leqvGetC leqvPutC)
open_if_ns ConLecheX86.Compose

structure AllF4b (code ro : Program) (V : Views) : Prop where
  /-- `lvl_simplify`, relative to the three level makers at the SAME tables view and `LKeep`. -/
  lvl_simplify : ∀ [XHost] [HostOf code ro] {T : Tables2} {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k →
    (ConLecheX86.F2.Prove.Store.mkLSuccVC T).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
    (ConLecheX86.F2.Prove.Store.mkLMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC T).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
    ConLecheX86.F2.Prove.Lvl.LvlC.LKeep T →
    (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify")
  /-- `lvl_equiv`, relative to `leqv_get`, `leqv_put`, `lvl_simplify` and `lvl_leq_core`. -/
  lvl_equiv : ∀ [XHost] [HostOf code ro] {T : Tables2} {k : Nat},
    XInfixAt ConLecheX86.Text.Version14.fn.lvl_equiv k →
    leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get") →
    leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put") →
    (ConLecheX86.F2.Prove.Lvl.LvlC.simpC T).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
    (ConLecheX86.F2.Prove.Lvl.LvlC.splitC T).Meets 0 (Kraken.Labels.label! "lvl_leq_split") →
    (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC T).Meets 0 (Kraken.Labels.label! "lvl_equiv")

theorem allF4b (code ro : Program) (V : Views) : AllF4b code ro V where
  lvl_simplify := fun hk hsucc hmax himax hkeep =>
    ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets hk hsucc hmax himax hkeep
  lvl_equiv := fun hk hget hput hsimp hcore =>
    ConLecheX86.F2.Prove.Lvl.Equiv.lvl_equiv_meets hk hget hput hsimp hcore

end ConLecheX86.F2.Compose
