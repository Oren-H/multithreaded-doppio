import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.FieldsF4
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Prove.Lvl.Zww
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Compose.Closed.st_mk_lsucc
import ConLecheX86.F2.Compose.Closed.st_mk_lmax
import ConLecheX86.F2.Compose.Closed.st_mk_limax
import ConLecheX86.F2.Compose.Closed.st_mk_lzero
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.Lvl.SubstMText

open Kraken.X64

namespace ConLecheX86.F2.Compose.F4

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (AllF4 AllF8 Views)

variable [XHost]

/-! ## The edges, each against the callee's field -/

/-! ## The leaves (no call edge to another function of the set): each function's own theorem -/

/-! ## The level bridge's own premise -/

theorem lvl_subst_whole_of_placements {code ro : Program} [HostOf code ro]
    (st_mk_lsucc : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (st_mk_lmax : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (st_mk_limax : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    {k_subst k_succ k_max k_imax : Nat}
    (h_subst : XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m k_subst)
    (h_succ : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k_succ)
    (h_max : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax k_max)
    (h_imax : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k_imax) :
    ∀ vi0, (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC (ConLecheX86.F2.Compose.Bridge.wTg vi0)).Meets 0
        (Kraken.Labels.label! "lvl_subst_m") := fun vi0 => by
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  exact ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets h_subst _
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G (st_mk_lsucc h_succ) (d := 0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G (st_mk_lmax h_max) (d := 0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G (st_mk_limax h_imax) (d := 0))

end ConLecheX86.F2.Compose.F4
