import ConLecheX86.F2.Prove.F7.Ira.Proof
import ConLecheX86.F2.Prove.F7.Ira.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Ira.Proof

open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Ira.Code

section Meets

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem iota_rec_at_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.iota_rec_at k) (n : Nat)
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hir : (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (RecEtaTele.iotaRecAtC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_rec_at") :=
  iotaRecAt_meets_code W K (code_eq_text ▸ hk) n hf hir hsf hsl

end Meets

end ConLecheX86.F2.Prove.F7.Ira.Proof
