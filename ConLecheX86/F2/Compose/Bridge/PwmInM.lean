import ConLecheX86.F2.Prove.F7.Pw164R8
import ConLecheX86.F2.Prove.Kept.PwmPut
import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.PwmKept
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86Text.Checker2
import AsmRead
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.Compose.HostOf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Kept.PwmPut

/-- `pwm_put`'s blocks are the text's function `pwm_put`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pwm_put := by rfl

end ConLecheX86.F2.Prove.Kept.PwmPut

namespace ConLecheX86.F2.Compose.Bridge.PwmInM

open ConLecheX86.F2.Prove.F7 (KView)
open ConLecheX86.F2.Prove.F7.Pw164 (PwmIn)

variable [XHost]

/-- **`PwmIn` through `KView.withEnv`**: the kept fields are the view's. -/
def lift {V : KView} (P : PwmIn V) : PwmIn (KView.withEnv V) where
  pwm := P.pwm
  set := P.set
  rest := P.rest
  cells := P.cells
  rest_set := P.rest_set
  pwm_set := P.pwm_set
  ok := P.ok
  ok_set := P.ok_set
  acc := P.acc
  geom_set := P.geom_set
  res := P.res

/-- **PWM's image inside the kept tables of the whole view over the map.** -/
def pwmInM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : _} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    PwmIn (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  pwm k := k.mem.fr.pwm
  set := ConLecheX86.Hand.Compose.PwmKept.withPwm
  rest S _ k := ConLecheX86.Hand.Compose.PwmKept.keptRestP M S k
  cells S B k := ConLecheX86.Hand.Compose.PwmKept.keptCellsW_split M S B k
  rest_set S _ k t := ConLecheX86.Hand.Compose.PwmKept.keptRestP_withPwm M S k t
  pwm_set k t := ConLecheX86.Hand.Compose.PwmKept.pwm_withPwm k t
  ok h := ConLecheX86.Hand.Compose.PwmKept.ok_pwm h
  ok_set h ht := ConLecheX86.Hand.Compose.PwmKept.keptOK_withPwm h ht
  acc := fun {_ B _} h => ConLecheX86.Hand.Compose.PwmKept.acc_pwm (M := M) (B := B) h
  geom_set hs := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.Hand.Compose.PwmKept.memSame_withPwm hs⟩
  res h := h.2.res

/-- At the whole view over the map (`prop_pw`'s contract `propPwC (WholeM.wholeKView M L)`). -/
def pwmInWhole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : _} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    PwmIn (KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :=
  lift (pwmInM M L)

/-- **`pwm_put` meets its contract in every host that places the text's `pwm_put`.** -/
theorem pwm_put_meets_placed {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (h : ConLecheX86.Text.Version14.fn.pwm_put <:+: code) :
    ConLecheX86.F2.Prove.Kept.PwmPut.pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) h
  exact ConLecheX86.F2.Prove.Kept.PwmPut.pwmPut_meets_code (ConLecheX86.F2.Prove.Kept.PwmPut.code_eq_text ▸ hk)

end ConLecheX86.F2.Compose.Bridge.PwmInM
