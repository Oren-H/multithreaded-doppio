import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.WkGenM
import ConLecheX86.F2.Compose.Bridge.WkKGen
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F11.G0.StripText
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.PartsOfM

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.Prove.F7 (cStackSlack)

variable [XHost]

theorem ib_iota_parts_of_c3M {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (ib_iota_parts_of_meets : ∀ (T : TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_of k → ∀ (nd : Nat), nd + 64 ≤ cStackSlack →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose") →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") →
      (ConLecheX86.F2.Prove.F11.spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len") →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.dropVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
      (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of"))
    (ib_pi_tele_meets : ∀ (T : TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (hll : ∀ nd : Nat, 16 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (nd : Nat) (h64 : 64 ≤ nd) (hnd : nd + 64 ≤ cStackSlack) :
    (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11IotaRead1_ib_iota_parts_of
  obtain ⟨_, hks⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_spine
  obtain ⟨_, hkal⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  obtain ⟨_, hksp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  obtain ⟨_, hkdv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_2_ib_drop_vars
  obtain ⟨_, hkgf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  obtain ⟨_, hklz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, hkso⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
  have hgfC := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hkgf
  have hgfC0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkgf
  exact ib_iota_parts_of_meets T hk nd hnd
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hkal)
    (@ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_meets _ RState T.I _ hksp)
    (hll nd (by omega))
    (ConLecheX86.F2.Compose.Closed.PartCallees.ib_pi_tele_closed_c3 (ro := ro) T ib_pi_tele_meets)
    (ConLecheX86.F2.Compose.Bridge.B22.spineLenK_of_spineLenC
      (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hks))
    (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hks)
    (ConLecheX86.F2.Compose.Bridge.dropVarsK_meets T
      (hV ▸ ConLecheX86.F2.Compose.Bridge.WkGenM.tgenWholeM M V.WL)
      (nw := 32) (by omega) hkdv
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets hklz hgfC0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 hkso hgfC0) hi1)

theorem ib_iota_parts_of_tierM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (ib_iota_parts_of_meets : ∀ (T : TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_of k → ∀ (nd : Nat), nd + 64 ≤ cStackSlack →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose") →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") →
      (ConLecheX86.F2.Prove.F11.spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len") →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.dropVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
      (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of"))
    (ib_pi_tele_meets : ∀ (T : TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hll : ∀ nd : Nat, 16 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "lift_loose"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (Mr : Nat) (hMs : Mr + 176 ≤ cStackSlack) :
    (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (112 + Mr)).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_of") :=
  ib_iota_parts_of_c3M (ro := ro) ib_iota_parts_of_meets ib_pi_tele_meets M V _
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) hll hi1 (112 + Mr) (by omega) (by omega)

end ConLecheX86.F2.Compose.Closed.PartsOfM
