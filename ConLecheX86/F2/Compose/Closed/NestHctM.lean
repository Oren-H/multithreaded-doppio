import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.ib_close_tele
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Compose.Closed.NestHctM

theorem close_tele_general_TM {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (c nd : Nat)
    (hc112 : 112 ≤ c) (hc : c + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnd : 40 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_close_tele
  obtain ⟨_, hk_ar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_abs_range
  obtain ⟨_, hk_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hap⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hla⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hpi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hbv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hle⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hpr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hwr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Closed.ib_close_tele_closed T hk c nd hnd hc
    (ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_of_absRangeCM M L T hV
      (fun st0 vi0 dd =>
        ConLecheX86.F2.Compose.Supply.Abs.absRange_native hk_ar hap hla hpi hbv hle hpr hwr st0 vi0 dd)
      c hc112 ConLecheX86.F2.Compose.Supply.Abs.dm32_slack48)
    (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M L T hV
      (ConLecheX86.F2.Compose.Closed.st_mk_pi_closed hk_pi) c)

theorem nest_hct_c3M {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ib_close_tele") :=
  close_tele_general_TM (ro := ro) M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl 112 1024 (by lia)
    (by unfold ConLecheX86.Prove.F7.cStackSlack; lia) (by lia)

end ConLecheX86.F2.Compose.Closed.NestHctM
