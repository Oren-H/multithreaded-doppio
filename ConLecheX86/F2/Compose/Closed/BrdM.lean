import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.View.Laws.OvlRead
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.BrdM

open ConLecheX86.Compose (HostOf)

variable [XHost]

theorem tierOfM_V_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V =
      ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL := rfl

theorem ib_block_reads_c3M {ro : Program}
    (ib_block_reads_c3m : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ∀ (Lk : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 144 ≤ nd →
      ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) →
      (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T Lk 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
      (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) (240 + nd)).Meets 0
        (Kraken.Labels.label! "ib_block_reads"))
    [HostOf ConLecheX86.Text.Version14.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (nd : Nat) (hnd : 144 ≤ nd)
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hrr : (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L 304).Meets 0
      (Kraken.Labels.label! "ib_rule_reads")) :
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      (ConLecheX86.F2.Prove.F11.Iota.crecV _ L) (240 + nd)).Meets 0 (Kraken.Labels.label! "ib_block_reads") :=
  ib_block_reads_c3m M V.WL _ (tierOfM_V_whole M V) hi1 L nd hnd
    (ConLecheX86.F2.Prove.View.ovlRead_of_img _ L) hrr

end ConLecheX86.F2.Compose.Closed.BrdM
