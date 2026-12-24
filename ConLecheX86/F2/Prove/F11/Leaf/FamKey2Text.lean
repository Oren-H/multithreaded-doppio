import ConLecheX86.F2.Prove.F11.Leaf.FamKey2
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.FamKey

open_if_ns ConLecheX86.Prove.F11.Leaf.FamKey ConLecheX86.Prove.F11.Leaf
open ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel
open ConLecheX86.F2.Prove.F11.Leaf.FamKeyCells
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK ListAt KindAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep)
set_option maxHeartbeats 4000000

section Proof

variable [XHost] (T : TierI)

theorem ib_family_key_checks_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.ib_family_key_checks k)
    (L : EnvLink T.V) (c nd : Nat) (hnd : 96 + c ≤ nd)
    (hTy : ∀ fe st img e, T.V.envOK fe st img e → ∀ n ci, fe.findV st n = some ci →
      (st.decodeE ci.cv.type).isSome)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : ∀ mode, (famTeleXK T mode L c).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hi1 : (inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks") :=
  fam_key_meets_code T (FamKeyCode.code_eq_text ▸ hk) L c nd hnd hTy hef hft hil hin hdq hi1

end Proof

end ConLecheX86.F2.Prove.F11.Leaf.FamKey
