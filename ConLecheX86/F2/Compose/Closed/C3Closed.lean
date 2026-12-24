import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Supply.PartIlp
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Prove.F5c.LiftIlp
import ConLecheX86.F2.Prove.F5c.LiftIlpXPlain

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.C3Closed

structure Callees : Prop where
  lvlSubstC_dw_wTg : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.lvl_subst k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      ∀ (i0 : ConLecheX86.Prove.Store.StoreTImg),
      (ConLecheX86.F2.Prove.F5c.lvlSubstC
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "lvl_subst")
  mkLListVC_of_native : ∀ [XHost] {V : ConLecheX86.Prove.Store.Tables2}
      (_G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V) {e : Int64},
      ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 e → ∀ {d : Nat} (hs : List (BitVec 32)),
      (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets d e

theorem part108Callees (H : Callees) : ConLecheX86.F2.Compose.Closed.PartC3.Callees where
  calleesDwT_of_texts :=
    ConLecheX86.F2.Compose.Supply.PartIlp.calleesDwT_of_texts H.lvlSubstC_dw_wTg H.mkLListVC_of_native
  inst_lparams_meets := fun hk cal => ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets hk cal
  inst_lparams_go_meets := fun hk cal => ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_go_meets hk cal
  ilpKW_of_native_dw := by
    intro _ _ L _ hnd hn
    exact ConLecheX86.F2.Prove.F5c.Lift.Ilp.ilpKW_of_native_dw L hnd hn
  instLPXK_of_native_plain_dw := by
    intro _ _ Lw T hTV L _ hnd hn
    exact ConLecheX86.F2.Prove.F5c.Lift.IlpX.instLPXK_of_native_plain_dw Lw T hTV L hnd hn

end ConLecheX86.F2.Compose.Closed.C3Closed
