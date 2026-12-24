import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.F2.Prove.F7.WhnfCoreCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.F2.Prove.F7
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)
variable {W K L}
variable (W K L)

theorem whnf_core_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.whnf_core k)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) :
    (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core") :=
  whnf_core_meets_code W K L (code_eq_text ▸ hk) H n hbelow

end ConLecheX86.F2.Prove.F7.WhnfCore
