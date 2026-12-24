import ConLecheX86.F2.Compose.Bridge.FvarDoor
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestState.DsClosedKeep
import ConLecheX86.F2.Prove.F11.NestState.WalkStackKeep
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.F11.NestState.WalkStackKeepText
import ConLecheX86.F2.Prove.F11.NestState.DsClosedKeepText
import ConLecheX86.F2.Prove.F11.G0.FvarRangeText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Closed.NestHwsM

theorem nest_dsClosedK_atM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC T).Meets 0
      (Kraken.Labels.label! "ib_nest_ds_closed") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_nest_state
  obtain ⟨_, h_fr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_fvar_range
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  exact ConLecheX86.F2.Prove.F11.NestSt.ib_nest_ds_closed_meets_keep hk T 112
    (by simp [ConLecheX86.Prove.F7.cStackSlack])
    (ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarRangeK_of_door M L T hV (Nat.le_refl 112)
      (@ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarDoor_of _ _ ConLecheX86.Model.RState T.I _ h_fr))

theorem nest_hws_atM {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0
      (Kraken.Labels.label! "ib_nest_walk_stack") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_nest_state
  exact ConLecheX86.F2.Prove.F11.NestSt.ib_nest_walk_stack_meets_keep hk T
    (nest_dsClosedK_atM (ro := ro) M L T hV)

theorem nest_dsClosedK_c3M {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_ds_closed") :=
  nest_dsClosedK_atM (ro := ro) M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL)

theorem nest_hws_c3M {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_walk_stack") :=
  nest_hws_atM (ro := ro) M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL)

/-! ## The tie-backs at the full map -/

end ConLecheX86.F2.Compose.Closed.NestHwsM
