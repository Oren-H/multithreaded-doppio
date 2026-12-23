import ConLecheX86.F2.Prove.F11.Nest.FrameMatesK
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F11 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

set_option maxRecDepth 1000000 in
theorem code_f2 : ConLecheX86.Text.F2.fn.ib_nest_group = ConLecheX86.Prove.F11.Nest.Code.IbNestGroup.code := rfl

variable [XHost]

theorem ib_nest_frame_mates_meets_K {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_group k)
    (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView) (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (frameMatesKC T 48).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates") :=
  ProofK.ib_nest_frame_mates_meets_K (code_f2 ▸ hk) T W hT hef hal

end ConLecheX86.F2.Prove.F11.Nest.FrameMatesAtF2
