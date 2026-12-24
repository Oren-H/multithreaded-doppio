import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.DivModAtC
import ConLecheX86.F2.Prove.F9.PinsC.SubstAll
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Supply.DivModAtE

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

theorem hSCA_closed [XHost] : ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.SubstConstAllMeetsF2 :=
  fun hk T _ hH => ConLecheX86.F2.Prove.F9.PinsC.SCA.subst_const_all_meets hk T hH

/-- **`divMod_at`** with no hypothesis: `divMod_at_d` with `hSCA_closed`. -/
theorem divMod_at_e {ro : Program} :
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
  ConLecheX86.F2.Compose.Supply.DivModAtC.divMod_at_d (ro := ro) hSCA_closed

end ConLecheX86.F2.Compose.Supply.DivModAtE
