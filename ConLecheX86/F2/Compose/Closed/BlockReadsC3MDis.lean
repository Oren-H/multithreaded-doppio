import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Closed.BlockReadsC3M
import ConLecheX86.F2.Compose.Closed.PartText
import ConLecheX86.F2.Compose.Closed.BlockReadsC3Dis

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.BlockReadsC3MDis

theorem ib_block_reads_c3m_dis {ro : Program}
    (h_iota_rec_of : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k → ∀ (nd nd1 nd2 : Nat), 64 ≤ nd →
      nd1 ≤ nd → nd2 ≤ nd →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
      (ConLecheX86.F2.Prove.F11.Iota.minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from") →
      (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
      (ConLecheX86.F2.Compose.Bridge.dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (h_minors_from : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") →
      (ConLecheX86.F2.Prove.F11.Iota.minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (h_pi_tele : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (ib_block_reads_c3_gen : ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat),
      144 ≤ nd →
      ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L 64).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") →
      (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T L 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
      (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T L) (240 + nd)).Meets 0
        (Kraken.Labels.label! "ib_block_reads")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ∀ (Lk : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 144 ≤ nd →
      ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) →
      (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T Lk 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
      (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) (240 + nd)).Meets 0
        (Kraken.Labels.label! "ib_block_reads") :=
  ConLecheX86.F2.Compose.Closed.BlockReadsC3M.ib_block_reads_c3m (ro := ro)
    (fun T L =>
      ConLecheX86.F2.Compose.Closed.PartText.ib_iota_rec_of_from_text h_iota_rec_of h_minors_from h_pi_tele T L)
    ib_block_reads_c3_gen

theorem ib_block_reads_c3m_dis2 {ro : Program}
    (h_iota_rec_of : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k → ∀ (nd nd1 nd2 : Nat), 64 ≤ nd →
      nd1 ≤ nd → nd2 ≤ nd →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
      (ConLecheX86.F2.Prove.F11.Iota.minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from") →
      (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
      (ConLecheX86.F2.Compose.Bridge.dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (h_minors_from : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") →
      (ConLecheX86.F2.Prove.F11.Iota.minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (h_pi_tele : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ∀ (Lk : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 144 ≤ nd →
      ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) →
      (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T Lk 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
      (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) (240 + nd)).Meets 0
        (Kraken.Labels.label! "ib_block_reads") :=
  ib_block_reads_c3m_dis (ro := ro) h_iota_rec_of h_minors_from h_pi_tele
    (fun T L nd hnd hov hio hrr =>
      ConLecheX86.F2.Compose.Closed.BlockReadsC3.ib_block_reads_c3_closed (ro := ro) T L nd hnd hov hio hrr)

end ConLecheX86.F2.Compose.Closed.BlockReadsC3MDis
