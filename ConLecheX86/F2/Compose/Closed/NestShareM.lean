import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.SFitWhole
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.Inst1KnotM
import ConLecheX86.F2.Compose.Bridge.AbsKnotM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.NestShareM

theorem inst1IK_m_tierOfM (M : LMap) {Lb : Nat} (hM : M.Is Lb) {ro : Program} [XHost]
    [HostOf ConLecheX86.Text.Version26.code ro]
    (V : ConLecheX86.F2.Compose.Views)
    (callees_of_places : ∀ st0 vi0, ConLecheX86.F2.Prove.Walk.CalleesM
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT
        (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) 16) :
    (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "inst1_m") := by
  obtain ⟨_, hkm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, _, hkgm, hkgp⟩ := ConLecheX86.F2.Prove.Walk.go_infix hkm
  show (ConLecheX86.F2.Prove.F11.Dread.inst1C (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
    (Kraken.Labels.label! "inst1_m")
  refine ConLecheX86.F2.Compose.Bridge.L38.meets_of_withSFit
    (ConLecheX86.F2.Compose.Bridge.L38.inst1C_fitM hM V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) 1024) ?_
  exact ConLecheX86.F2.Compose.Bridge.L38.inst1I_of_nativeM M V.WL
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Prove.F11.TierI.store_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V))
    (ConLecheX86.F2.Prove.F11.TierI.setStore_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V))
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) (dm := 16) (by omega) (by decide)
    (fun st0 vi0 g dd => ConLecheX86.F2.Compose.Bridge.L38.inst1NC_meets_of_inst1C
      (ConLecheX86.F2.Prove.Walk.Inst1M.inst1M_meets_text hkm (callees_of_places st0 vi0)
        (ConLecheX86.F2.Prove.Walk.go_meets (callees_of_places st0 vi0) hkgm hkgp) g dd))

theorem abs1IK_tierOfM (M : LMap) [XHost] (V : ConLecheX86.F2.Compose.Views)
    (abs1_of_callees : ∀ st0 vi0 dd, (ConLecheX86.F2.Prove.Walk.walkAbs1C
      (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) 0 dd).Meets (dd + 32) (Kraken.Labels.label! "abs1"))
    (abs1IK_of_abs1I : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {nd : Nat} {entry : Int64},
      (ConLecheX86.F2.Prove.F7.Infer.abs1I T.V nd).Meets 0 entry →
      (ConLecheX86.F2.Prove.F11.Leaf.abs1IK T nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.Leaf.abs1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "abs1") := by
  have h : (ConLecheX86.F2.Prove.F7.Infer.abs1I
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 1024).Meets 0 (Kraken.Labels.label! "abs1") :=
    ConLecheX86.F2.Compose.Bridge.AbsKnotM.abs1I_of_nativeM M V.WL (dm := 0) (by omega) (by decide)
      abs1_of_callees
  exact abs1IK_of_abs1I (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h

theorem nestContainerC_tierOfM (M : LMap) [XHost]
    (V : ConLecheX86.F2.Compose.Views)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (ib_nest_container_closed_c3 : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (W : ConLecheX86.F2.Prove.F7.KView),
      T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W → ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
        ConLecheX86.F2.Prove.F11.Nest.TierTypes T →
        (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L 80).Meets 0
          (Kraken.Labels.label! "ib_nest_container")) :
    (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 80).Meets 0
      (Kraken.Labels.label! "ib_nest_container") :=
  ib_nest_container_closed_c3
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfM_VR M V) EL
    (ConLecheX86.F2.Prove.F11.Nest.tierTypes_of (ConLecheX86.F2.Compose.TierM.tierOfM_VR M V))

theorem quotSlot_tierOfM (M : LMap) [XHost] (V : ConLecheX86.F2.Compose.Views)
    (quotSlot_of_pins : ∀ {W : ConLecheX86.F2.Prove.F7.KView},
      (∀ fe st hs, W.hOK fe st hs → ConLecheX86.Prove.F9.Pin.PinsOK st hs) →
      ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot W) :
    ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V :=
  quotSlot_of_pins fun _ _ _ h => h.bi

end ConLecheX86.F2.Compose.Closed.NestShareM
