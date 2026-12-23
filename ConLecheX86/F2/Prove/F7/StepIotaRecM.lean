import ConLecheX86.F2.Compose.Closed.PartIotaRecM
import ConLecheX86.F2.Prove.F7.IotaRecText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F7.StepIotaRecM

variable [XHost]

theorem iotaRecM_meets (M : LMap) (V : ConLecheX86.F2.Compose.Views) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.iota_rec k)
    (oI : ConLecheX86.F2.Compose.IotaRecOutM M V) (n : Nat)
    (hb : ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) V.Knot (n + 1))
    (hpm : (ConLecheX86.F2.Prove.F7.prepareMajorC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      V.Knot n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (ConLecheX86.F2.Prove.F7.iotaRecC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      V.Knot n).Meets 0 (Kraken.Labels.label! "iota_rec") := by
  obtain ⟨nd, hnd, h_ct, h_ilp, h_irr, h_is, h_ls, h_rba, h_lp, h_dl, h_ica, h_icf, h_iio, h_le⟩ := oI
  exact ConLecheX86.F2.Prove.F7.IotaRec.iota_rec_meets
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot hk n nd hnd
    h_ct (h_dl n hb) hf h_ilp h_irr h_is (h_ica n hb) (h_icf n hb) (h_iio n hb) (h_le n) h_ls hpm h_rba
    hsf hsl h_lp

end ConLecheX86.F2.Prove.F7.StepIotaRecM
