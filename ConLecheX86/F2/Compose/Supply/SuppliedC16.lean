import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.CalleesMapC16
import ConLecheX86.F2.Compose.Supply.ArmsMapC16
import ConLecheX86.F2.Compose.Supply.HlbMapC16
import ConLecheX86.F2.Compose.Supply.QaInstallC16
import ConLecheX86.F2.Compose.Supply.QaOutMapC16
import ConLecheX86.F2.Compose.Supply.InstallsMapC16
import ConLecheX86.F2.Compose.Supply.InstLinkM
import ConLecheX86.F2.Compose.Supply.Edges
import ConLecheX86.F2.Compose.Supply.CcvEnvMapC16
import ConLecheX86.F2.Compose.Supply.NamesConstsAt
import ConLecheX86.F2.Compose.Supply.NamesPassAt
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.WrapM
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Compose.Closed.env_find
import ConLecheX86.F2.Prove.F9.ArmsBridgeEnvM
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Supply.QaPinFormC16
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Compose.Supply.NamesFirstAt
import ConLecheX86.Hand.Compose.NamesFirstClosed

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.CalleesMapC16 (Supplied WhnfAt)

namespace ConLecheX86.F2.Compose.Supply.SuppliedC16

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]

include ro

/-- **`env_find` at every map**. -/
theorem find_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.envFindCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  exact ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM.envFind_bridge (viewsAt P.M P.Lw P.is n).O P.M
    (viewsAt P.M P.Lw P.is n).LR (ConLecheX86.F2.Compose.Closed.env_find_closed hk)

/-- **`lps_nodup` at every map**. -/
theorem nodup_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.lpsNodupCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lps_nodup") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Supply.QaOutMapC16.p_lps_nodup
  exact ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM.lpsNodup_bridge (viewsAt P.M P.Lw P.is n).O P.M
    (viewsAt P.M P.Lw P.is n).LR (ConLecheX86.Prove.F9.LpsNodup.lps_nodup_meets hk)

/-- **`cv_resolve` at every map**. -/
theorem resolve_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.resolveCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "cv_resolve") :=
  ConLecheX86.F2.Compose.Supply.CcvEnvMapC16.resolve_at (ro := ro) armsAt
    (fun P n {_} hk hC hW hU =>
      ConLecheX86.F2.Compose.Bridge.CcvArmsB.WrapM.resolve_bridgeM (viewsAt P.M P.Lw P.is n).O P.M
        (viewsAt P.M P.Lw P.is n).LR (viewsAt P.M P.Lw P.is n).WL
        (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n) hk hC hW hU) P n

/-- **`ensure_sort` at every map, from `whnf` at the map's knot view**. -/
theorem ensureSort_at (P : MapAt) (n : Nat) (hw : WhnfAt P n) :
    (ConLecheX86.F2.Prove.F9.Arms.ensureSortCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "ensure_sort") :=
  ConLecheX86.F2.Compose.Supply.CcvEnvMapC16.ensureSort_at (ro := ro) armsAt _ _ P n
    (fun h => ConLecheX86.F2.Compose.Bridge.CcvArmsB.WrapM.ensureSort_bridgeM (viewsAt P.M P.Lw P.is n).O P.M
      (viewsAt P.M P.Lw P.is n).LR (viewsAt P.M P.Lw P.is n).WL
      (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n) h)
    hw

theorem install_edge : ∀ {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {rd : ConLecheX86.Model.Parse.LineReader}
      {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
      (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
      (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat), (tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) →
      ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame →
      ∀ {l : Int64}, (ConLecheX86.F2.Prove.Env.InstallV.installVC K tag).Meets 0 l →
        (ConLecheX86.F2.Prove.F9.Arms.installCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) tag).Meets 0 l :=
  fun {_} O M {_} {_} {_} {_} L K tag htag4 hKA {_} h =>
    ConLecheX86.F2.Compose.Supply.Edges.installC_of_installVC
      (L := ConLecheX86.F2.Compose.Supply.InstLinkM.instLinkWhole O M L K tag htag4 hKA) (h := h)

/-- **`Supplied` at every call**, at `qaOut_c16`'s two hypotheses. -/
theorem supplied_c16
    (hpin : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pinHitC.Meets 0 (Kraken.Labels.label! "quot_pin_hit"))
    (hform : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.formC.Meets 0 (Kraken.Labels.label! "quot_form_ok")) :
    ∀ a : CallArgs, Supplied (mapAtOf a) a.b.size := fun a =>
  { find := find_at (ro := ro) (mapAtOf a) a.b.size
    lit := ConLecheX86.F2.Compose.Supply.ArmsMapC16.litShape_at (ro := ro) (mapAtOf a) a.b.size
    nodup := nodup_at (ro := ro) (mapAtOf a) a.b.size
    hlb := ConLecheX86.F2.Compose.Supply.HlbMapC16.hlb_at (ro := ro) (mapAtOf a) a.b.size
    first := ConLecheX86.F2.Compose.Supply.NamesFirstAt.first_at (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro)) (mapAtOf a) a.b.size
    names := ConLecheX86.F2.Compose.Supply.NamesConstsAt.names_at (ro := ro) (mapAtOf a) a.b.size
    pass := ConLecheX86.F2.Compose.Supply.NamesPassAt.pass_at (ro := ro) (mapAtOf a) a.b.size
    allLP := ConLecheX86.F2.Compose.Supply.ArmsMapC16.allLP_at (ro := ro) (mapAtOf a) a.b.size
    resolve := resolve_at (ro := ro) (mapAtOf a) a.b.size
    ensureSort := ensureSort_at (ro := ro) (mapAtOf a) a.b.size
    qa := ConLecheX86.F2.Compose.Supply.QaInstallC16.qaOut_c16 (ro := ro) (mapAtOf a) a.b.size hpin hform
    install1 := ConLecheX86.F2.Compose.Supply.InstallsMapC16.installAx_at (ro := ro)
      (fun L2 M Lw => ConLecheX86.F2.Compose.Supply.QaInstallC16.theOuterCM_keep (L2 := L2) M Lw)
      (install_edge (ro := ro)) (mapAtOf a) a.b.size
    install2 := ConLecheX86.F2.Compose.Supply.InstallsMapC16.installDefn_at (ro := ro)
      (fun L2 M Lw => ConLecheX86.F2.Compose.Supply.QaInstallC16.theOuterCM_keep (L2 := L2) M Lw)
      (install_edge (ro := ro)) (mapAtOf a) a.b.size
    install3 := ConLecheX86.F2.Compose.Supply.InstallsMapC16.installThm_at (ro := ro)
      (fun L2 M Lw => ConLecheX86.F2.Compose.Supply.QaInstallC16.theOuterCM_keep (L2 := L2) M Lw)
      (install_edge (ro := ro)) (mapAtOf a) a.b.size
    install4 := ConLecheX86.F2.Compose.Supply.InstallsMapC16.installOpaque_at (ro := ro)
      (fun L2 M Lw => ConLecheX86.F2.Compose.Supply.QaInstallC16.theOuterCM_keep (L2 := L2) M Lw)
      (install_edge (ro := ro)) (mapAtOf a) a.b.size
    stdAx := ConLecheX86.F2.Compose.Supply.ArmsMapC16.stdAx_at (ro := ro) (mapAtOf a) a.b.size
    trust := ConLecheX86.F2.Compose.Supply.ArmsMapC16.trust_at (ro := ro) (mapAtOf a) a.b.size
    ofRed := ConLecheX86.F2.Compose.Supply.ArmsMapC16.ofRed_at (ro := ro) (mapAtOf a) a.b.size }

theorem supplied : ∀ a : CallArgs, Supplied (mapAtOf a) a.b.size :=
  supplied_c16 (ro := ro) (ConLecheX86.F2.Compose.Supply.QaPinFormC16.hpin_c16 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.QaPinFormC16.hform_c16 (ro := ro))

end ConLecheX86.F2.Compose.Supply.SuppliedC16
