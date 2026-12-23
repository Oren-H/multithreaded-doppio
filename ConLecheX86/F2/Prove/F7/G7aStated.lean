import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.PropPwLsub
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F7.FnzTop
import ConLecheX86.F2.Prove.F7.UnitLikeStruct
import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86.Hand.Lx.KIlpX
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.F2.Prove.F7.Pw164End
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F7.G7aStated
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`prop_pw`** (the first function of the text `prop_pw.s`), at stack need `nd`, at least 256 bytes above
`lvl_subst`'s need `ndS`, with PWM's image inside the kept tables and the contract of `pwm_put`. -/
theorem prop_pw_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd ndS : Nat)
    (hnd : ndS + 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hls : (ConLecheX86.F2.Prove.F7.lvlSubstK W ndS).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hlsub : (ConLecheX86.F2.Prove.F7.PropPw.lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub"))
    (P : ConLecheX86.F2.Prove.F7.Pw164.PwmIn (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hpp : ConLecheX86.F2.Prove.Kept.PwmPut.pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put")) :
    (ConLecheX86.F2.Prove.F7.propPwC W nd).Meets 0 (Kraken.Labels.label! "prop_pw") :=
  ConLecheX86.F2.Prove.F7.Pw164End.prop_pw_meets_closed W hk nd ndS hnd hef heft hls hz hlsub P hpp

theorem prop_pw_lsub_meets (ndS : Nat) : ConLecheX86.F2.Prove.F7.PropPw.PropPwLsubMeets W ndS :=
  ConLecheX86.F2.Prove.F7.PropPw.prop_pw_lsub_meets' W ndS

end ConLecheX86.F2.Prove.F7.G7aStated
