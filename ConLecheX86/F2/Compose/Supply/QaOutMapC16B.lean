import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.QaOutMapC16
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F9.ArmsBridgePinsM
import ConLecheX86.F2.Prove.F9.ArmsLink
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.QuotPreds
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.F2.Prove.F9.PinsB.QuotPredsText
import ConLecheX86.F2.Prove.Env.EnvFindText
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)

namespace ConLecheX86.F2.Compose.Supply.QaOutMapC16

theorem p_quot_preds_ok : ConLecheX86.Text.F2.fn.quot_preds_ok <:+: ConLecheX86.Text.Version29.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_quot_preds_ok

theorem pin_at [XHost] (P : MapAt) (n : Nat)
    (hpin : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pinHitC.Meets 0 (Kraken.Labels.label! "quot_pin_hit")) :
    (ConLecheX86.F2.Prove.F9.Arms.quotPinCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR)).Meets 0 (Kraken.Labels.label! "quot_pin_hit") :=
  ConLecheX86.F2.Prove.F9.Arms.BridgePinsM.quotPin_bridge P.M _ _ hpin

theorem form_at [XHost] (P : MapAt) (n : Nat)
    (hform : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.formC.Meets 0 (Kraken.Labels.label! "quot_form_ok")) :
    (ConLecheX86.F2.Prove.F9.Arms.quotFormCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR)).Meets 0 (Kraken.Labels.label! "quot_form_ok") :=
  ConLecheX86.F2.Prove.F9.Arms.BridgePinsM.quotForm_bridge P.M _ _ hform

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version29.code ro]

include ro

theorem quot_preds_ok_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.QuotPreds.quotPredsC.Meets 0 (Kraken.Labels.label! "quot_preds_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_quot_preds_ok
  obtain ⟨_, hf⟩ := HostOf.placed (ro := ro) p_env_find
  exact ConLecheX86.F2.Prove.F9.PinsB.QuotPreds.quot_preds_ok_meets hk
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hf)

theorem preds_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.quotPredsCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR)).Meets 0 (Kraken.Labels.label! "quot_preds_ok") :=
  ConLecheX86.F2.Prove.F9.Arms.BridgePinsM.quotPreds_bridge P.M _ _ (quot_preds_ok_c16 (ro := ro))

theorem qaOut_at (P : MapAt) (n : Nat)
    (hpin : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pinHitC.Meets 0 (Kraken.Labels.label! "quot_pin_hit"))
    (hform : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.formC.Meets 0 (Kraken.Labels.label! "quot_form_ok"))
    (hI : (ConLecheX86.F2.Prove.F9.Arms.installQuotCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR)).Meets 0 (Kraken.Labels.label! "env_install_quot")) :
    ConLecheX86.F2.Prove.F9.Arms.Link.QaOut
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR) where
  pin := pin_at P n hpin
  preds := preds_at (ro := ro) P n
  form := form_at P n hform
  install := hI

end ConLecheX86.F2.Compose.Supply.QaOutMapC16
