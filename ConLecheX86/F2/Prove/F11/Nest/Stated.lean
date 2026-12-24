import ConLecheX86.F2.Prove.F11.Nest.Container
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2
import ConLecheX86.F2.Prove.F11.Nest.GroupCtors
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Nest.GroupCtorsText
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainerText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.Stated

open_if_ns ConLecheX86.F2.Prove.F11.Nest

variable [XHost]

theorem ib_nest_container_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_container k) (T : TierI)
    (W : ConLecheX86.F2.Prove.F7.KView) (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hty : TierTypes T)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container") :=
  ConLecheX86.F2.Prove.F11.Nest.Proof.ib_nest_container_meets
    (ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer.code_eq_text ▸ hk) T W hT L hty hef hal hsb hsl

end ConLecheX86.F2.Prove.F11.Nest.Stated
