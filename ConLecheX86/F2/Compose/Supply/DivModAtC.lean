import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.DivModAt
import ConLecheX86.F2.Compose.Values.F9PinsCapM
import ConLecheX86.F2.Compose.Values.PinsVICapM
import ConLecheX86.Hand.F2.Compose.Supply.PartRecOKR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Supply.DivModAtC

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt outerAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

/-- **`divMod_at`**, relative to `hSCA` and `hVal` only. -/
theorem divMod_at_c {ro : Program}
    (hSCA : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.SubstConstAllMeetsF2)
    (hVal : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (P : MapAt) (n : Nat)
      (x : ConLecheX86.F2.Prove.F9.Arms.AArgsR (armsAt P n) ConLecheX86.F2.Prove.F9.Arms.RecK),
      ConLecheX86.F2.Prove.F9.Arms.RecOKR (armsAt P n) x.d x.σ x.a →
      ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((ConLecheX86.F2.Prove.F9.Arms.stOR (armsAt P n) x.σ).decodeE v).isSome) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      ∀ {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k →
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS →
      XInfixAt ConLecheX86.Text.Version37.fn.subst_const0 kS0 →
      XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA →
      XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC →
      ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.PinsC.divModXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "div_mod_pin") :=
  ConLecheX86.F2.Compose.Supply.DivModAt.divMod_at_of (ro := ro) hSCA
    (fun P n i0 => ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap_keep (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR i0)
    (fun P n i0 W => ConLecheX86.F2.Compose.Values.PinsVICapM.pinsCI_cap (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR i0 W)
    (fun _ _ P n {_Lw'} hM i0 W => ConLecheX86.F2.Compose.Values.PinsVICapM.pinsVI_cap (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR hM i0 W)
    hVal

theorem divMod_at_d {ro : Program}
    (hSCA : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.SubstConstAllMeetsF2) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      ∀ {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k →
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS →
      XInfixAt ConLecheX86.Text.Version37.fn.subst_const0 kS0 →
      XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA →
      XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC →
      ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.PinsC.divModXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "div_mod_pin") :=
  divMod_at_c (ro := ro) hSCA
    (fun _ _ x h => ConLecheX86.F2.Compose.Supply.PartRecOK.decodeE_of_recOKR x h)

end ConLecheX86.F2.Compose.Supply.DivModAtC
