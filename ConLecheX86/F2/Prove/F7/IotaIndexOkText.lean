import ConLecheX86.F2.Prove.F7.IotaIndexOk
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.IotaB.Idx

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.iota_index_ok := by rfl

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem iota_index_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.iota_index_ok k) {ndp : Nat}
    (hndp : ndp + 64 ≤ cStackSlack)
    (hpr : (ConLecheX86.F2.Prove.F7.IotaB.piResidualK V ndp).Meets 0 (Kraken.Labels.label! "pi_residual"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (n : Nat) (hdl : (ConLecheX86.F2.Prove.F7.Arm.listC V K n).Meets 0 (Kraken.Labels.label! "defeq_list")) :
    (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK V K n).Meets 0 (Kraken.Labels.label! "iota_index_ok") :=
  iota_index_ok_meets_code V K (code_eq_text ▸ hk) hndp hpr hsl hsf n hdl

end ConLecheX86.F2.Prove.F7.IotaB.Idx
