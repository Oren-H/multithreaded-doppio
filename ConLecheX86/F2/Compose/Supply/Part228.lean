import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Leaf.FamTele
import ConLecheX86.F2.Prove.F11.Leaf.FamKey2
import ConLecheX86.F2.Prove.F11.G2.ConsAfterDescCheck
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Prove.F5c.LiftIlpXPlain
import ConLecheX86Text.F2
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.F11.Leaf.FamKey2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Compose.Supply.Part228

/-! ## The view fact of `ib_family_key_checks` -/

theorem found_types_of_withEnv [XHost] (W : ConLecheX86.F2.Prove.F7.KView) {fe : EnvV} {st img e}
    (h : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envOK fe st img e) :
    ∀ n ci, fe.findV st n = some ci → (st.decodeE ci.cv.type).isSome = true :=
  fun n ci hf =>
    (show ConLecheX86.F2.Prove.F7.EnvOKW fe st img e from h).types n ci hf

/-! ## The two fields -/

theorem ib_family_key_checks_field [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.ib_family_key_checks k) (c : Nat)
    (hTy : ∀ fe st img e, T.V.envOK fe st img e → ∀ n ci, fe.findV st n = some ci →
      (st.decodeE ci.cv.type).isSome)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : ∀ mode, (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L c).Meets 0
      (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "defeq"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    ∀ nd : Nat, 96 + c ≤ nd →
      (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks") :=
  fun nd hnd =>
    ConLecheX86.F2.Prove.F11.Leaf.FamKey.ib_family_key_checks_meets_f2 T hk L c nd (by omega) hTy hef hft hil
      hin hdq hi1

/-! ## `ib_cons_ctors`'s field (keep form) -/

/-! ## At the value (`Tier.tierOf V`) -/

end ConLecheX86.F2.Compose.Supply.Part228
