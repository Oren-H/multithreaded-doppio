import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.WkGenM
import ConLecheX86.F2.Compose.Bridge.WkKGen
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Bridge.StripPisKW
import ConLecheX86.F2.Compose.Bridge.DropVarsKW
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.BlockReadsC3M

theorem dropVarsKW_c3m [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (nd : Nat) (h64 : 64 ≤ nd) :
    (ConLecheX86.F2.Compose.Bridge.dropVarsKWC T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars") := by
  obtain ⟨_, hkdv⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_2_ib_drop_vars
  obtain ⟨_, hkz⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, hks⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
  obtain ⟨_, hkf⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  exact ConLecheX86.F2.Compose.Bridge.B70.dropVarsKW_of_dropVarsK T (fun _ => True)
    (ConLecheX86.F2.Compose.Bridge.dropVarsK_meets T
      (hV ▸ ConLecheX86.F2.Compose.Bridge.WkGenM.tgenWholeM M L)
      (nw := 32) (by omega) hkdv
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets hkz
        (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf))
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 hks hkf) hi1)

theorem iotaRecOf_c3m_free {ro : Program}
    (ib_iota_rec_of_from_text : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k k_sp k_al k_mf : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      XInfixAt ConLecheX86.Text.F2.fn.spine k_sp →
      XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al →
      XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k_mf →
      ∀ nd nd1 nd2 : Nat, 64 ≤ nd → nd1 ≤ nd → nd2 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
      (ConLecheX86.F2.Compose.Bridge.dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ∀ (Lk : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 64 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T Lk nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") := by
  intro _ _ M L2 L T hV hi1 Lk nd h64
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11IotaRead1_ib_iota_rec_of
  obtain ⟨_, hksp⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_spine
  obtain ⟨_, hkal⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  obtain ⟨_, hkmf⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11IotaRead1_ib_minors_from
  obtain ⟨_, hkpsp⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  exact ib_iota_rec_of_from_text T Lk hk hksp hkal hkmf
    nd nd nd h64 (Nat.le_refl nd) (Nat.le_refl nd)
    (ConLecheX86.F2.Compose.Bridge.B64K.stripPisKW_meets T hkpsp nd)
    (dropVarsKW_c3m (ro := ro) M L T hV hi1 nd h64)

theorem ib_block_reads_c3m {ro : Program}
    (ib_iota_rec_of_from_text : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k k_sp k_al k_mf : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      XInfixAt ConLecheX86.Text.F2.fn.spine k_sp →
      XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al →
      XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k_mf →
      ∀ nd nd1 nd2 : Nat, 64 ≤ nd → nd1 ≤ nd → nd2 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
      (ConLecheX86.F2.Compose.Bridge.dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (ib_block_reads_c3_gen : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat),
      144 ≤ nd →
      ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L 64).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") →
      (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T L 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
      (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) (240 + nd)).Meets 0
        (Kraken.Labels.label! "ib_block_reads")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ∀ (Lk : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 144 ≤ nd →
      ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) →
      (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T Lk 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
      (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) (240 + nd)).Meets 0
        (Kraken.Labels.label! "ib_block_reads") := by
  intro _ _ M L2 L T hV hi1 Lk nd hnd hov hrr
  exact ib_block_reads_c3_gen T Lk nd hnd hov
    (iotaRecOf_c3m_free (ro := ro) ib_iota_rec_of_from_text M L T hV hi1 Lk 64 (Nat.le_refl 64)) hrr

end ConLecheX86.F2.Compose.Closed.BlockReadsC3M
