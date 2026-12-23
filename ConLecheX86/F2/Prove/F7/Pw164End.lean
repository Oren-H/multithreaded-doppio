import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.Pw164Regions
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.Compose.HostOf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164End

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView)

set_option linter.unusedVariables false in
/-- **`prop_pw`** at stack need `nd`, at least 256 bytes above `lvl_subst`'s need `ndS`: the stated
form with the table of the function's own regions as the only thing added. -/
theorem prop_pw_meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k)
    (nd ndS : Nat)
    (hnd : ndS + 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hls : (ConLecheX86.F2.Prove.F7.lvlSubstK W ndS).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hlsub : (ConLecheX86.F2.Prove.F7.PropPw.lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub"))
    (hreg : ConLecheX86.F2.Prove.F7.Pw164.Regions W nd) :
    (propPwC W nd).Meets 0 (Kraken.Labels.label! "prop_pw") :=
  ConLecheX86.F2.Prove.F7.Pw164.prop_pw_meets_code W hk nd (by omega) heft hz hef
    ⟨ndS, by omega, hlsub⟩ hreg

set_option linter.unusedVariables false in
/-- **The stated form with PWM added**: every region of `prop_pw` is proved, so the table closes itself and
the theorem stands on the six callee contracts and PWM's image inside the kept tables. -/
theorem prop_pw_meets_closed {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k)
    (nd ndS : Nat)
    (hnd : ndS + 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hls : (ConLecheX86.F2.Prove.F7.lvlSubstK W ndS).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hlsub : (ConLecheX86.F2.Prove.F7.PropPw.lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub"))
    (P : ConLecheX86.F2.Prove.F7.Pw164.PwmIn (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hpp : ConLecheX86.F2.Prove.Kept.PwmPut.pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put")) :
    (propPwC W nd).Meets 0 (Kraken.Labels.label! "prop_pw") :=
  ConLecheX86.F2.Prove.F7.Pw164.prop_pw_meets_all W hk nd (by omega) heft hz hef ⟨ndS, by omega, hlsub⟩ P hpp

end ConLecheX86.F2.Prove.F7.Pw164End
