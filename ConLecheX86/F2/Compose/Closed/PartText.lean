import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.StructUsedLater
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Compose.Bridge.DropVarsKW
import ConLecheX86.F2.Prove.F11.G0.StructUsedLaterText
import ConLecheX86.F2.Prove.F11.G0.StripText
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.PartText

variable [XHost]

theorem ib_iota_rec_of_from_text
    (h_iota_rec_of : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k → ∀ (nd nd1 nd2 : Nat), 64 ≤ nd →
      nd1 ≤ nd → nd2 ≤ nd →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
      (ConLecheX86.F2.Prove.F11.Iota.minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from") →
      (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
      (ConLecheX86.F2.Compose.Bridge.dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
      (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (h_minors_from : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") →
      (ConLecheX86.F2.Prove.F11.Iota.minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (h_pi_tele : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
      (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k k_sp k_al k_mf : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k)
    (p_spine : XInfixAt ConLecheX86.Text.F2.fn.spine k_sp)
    (p_alloc : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al)
    (p_minors_from : XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k_mf) :
    ∀ nd nd1 nd2 : Nat, 64 ≤ nd → nd1 ≤ nd → nd2 ≤ nd →
    (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
    (ConLecheX86.F2.Compose.Bridge.dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
    (ConLecheX86.F2.Prove.F11.Iota.iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") :=
  fun nd nd1 nd2 h64 hnd1 hnd2 hsp hdv =>
    h_iota_rec_of T L hk nd nd1 nd2 h64 hnd1 hnd2
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 p_alloc)
      (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 p_spine)
      (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 p_spine)
      (h_minors_from T p_minors_from
        (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 p_alloc)
        (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 p_spine)
        (h_pi_tele T hk))
      hsp hdv

end ConLecheX86.F2.Compose.Closed.PartText
