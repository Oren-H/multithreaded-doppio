import ConLecheX86.F2.Prove.F7.Pw164R1
import ConLecheX86.F2.Prove.F7.Pw164R1b
import ConLecheX86.F2.Prove.F7.Pw164R2
import ConLecheX86.F2.Prove.F7.Pw164R3
import ConLecheX86.F2.Prove.F7.Pw164R4Tsp
import ConLecheX86.F2.Prove.F7.Pw164R4Htp
import ConLecheX86.F2.Prove.F7.Pw164R5
import ConLecheX86.F2.Prove.F7.Pw164R6
import ConLecheX86.F2.Prove.F7.Pw164R7
import ConLecheX86.F2.Prove.F7.Pw164R8
import ConLecheX86.F2.Prove.F7.Pw164R9

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView)

/-- **The twenty-eight regions close `Regions W nd`**. The callee contracts `Regions` carries are
introduced from its conclusion and passed to the regions that call. -/
theorem regions_all {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (P : PwmIn (KView.withEnv W))
    (hpp : ConLecheX86.F2.Prove.Kept.PwmPut.pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put")) :
    Regions W nd := by
  intro hnd heft hz hef ⟨ndS, hndS, hls⟩ x R ra t i
  cases i with
  | entry => exact r_entry W hk nd x R ra t
  | walk h φc => exact r_walk W hk nd x R ra t h φc
  | app h φc => exact r_app W hk nd x R ra t h φc
  | head h v φc => exact r_head W hk nd x R ra t h v φc
  | constE h c us φc => exact r_constE W hk nd P x R ra t h c us φc
  | pwmMiss h c us φc => exact r_pwmMiss W hk nd hnd hef x R ra t h c us φc
  | projE h S y i φc => exact r_projE W hk heft nd hnd x R ra t h S y i φc
  | tsp T md φc => exact r_tsp W hk nd x R ra t T md φc
  | tspPi root h d md φc => exact r_tspPi W hk nd x R ra t root h d md φc
  | tspNpi root h d v md φc => exact r_tspNpi W hk nd x R ra t root h d v md φc
  | tspApp root h d n md φc => exact r_tspApp W hk nd x R ra t root h d n md φc
  | htp root hd d n v md φc => exact r_htp W hk nd x R ra t root hd d n v md φc hef hnd
  | bd ee kk n md φc => exact r_bd W hk nd x R ra t ee kk n md φc
  | peel ee kp inn md φc => exact r_peel W hk nd x R ra t ee kp inn md φc
  | peelK ee kp inn md φc => exact r_peelK W hk nd x R ra t ee kp inn md φc
  | peel0 ee inn md φc => exact r_peel0 W hk nd x R ra t ee inn md φc
  | uw0 ee kp inn md φc => exact r_uw0 W hk nd x R ra t ee kp inn md φc
  | uw ee f kp inn md φc => exact r_uw W hk nd x R ra t ee f kp inn md φc hnd hef
  | uwDone ee kp inn md φc => exact r_uwDone W hk nd x R ra t ee kp inn md φc
  | res ee inn md φc => exact r_res W hk nd x R ra t ee inn md φc
  | resSort ee u inn md φc => exact r_resSort W hk nd x R ra t ee u inn md φc hnd hz
  | c1 pw md φc => exact r_c1 W hk nd x R ra t pw md φc
  | c2 u subs md inn φc => exact r_c2 W hk nd ndS hndS hz hls x R ra t u subs md inn φc
  | ret0 φc => exact r_ret0 W hk nd x R ra t φc
  | ret1 φc => exact r_ret1 W hk nd x R ra t φc
  | r0 φc => exact r_r0 W hk nd x R ra t φc
  | r1 φc => exact r_r1 W hk nd x R ra t φc
  | out v σ' φ' => exact r_out W hk nd P hpp x R ra t v σ' φ'

/-- **`prop_pw` meets its contract**, with no open cut, through `Pw164Base.prop_pw_meets_code`. -/
theorem prop_pw_meets_all {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (hnd : 256 ≤ nd)
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hlsub : ∃ ndS, ndS + 64 ≤ nd ∧
      (ConLecheX86.F2.Prove.F7.PropPw.lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub"))
    (P : PwmIn (KView.withEnv W))
    (hpp : ConLecheX86.F2.Prove.Kept.PwmPut.pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put")) :
    (propPwC W nd).Meets 0 (Kraken.Labels.label! "prop_pw") :=
  prop_pw_meets_code W hk nd hnd heft hz hef hlsub
    (regions_all W hk nd P hpp)

end ConLecheX86.F2.Prove.F7.Pw164
