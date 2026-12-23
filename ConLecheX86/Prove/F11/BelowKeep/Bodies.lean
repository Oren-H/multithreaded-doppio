import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.M4a.Real

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore
open ConLecheX86.Prove.F11.BelowKeep.Defeq

namespace ConLecheX86.Prove.F11.BelowKeep.Bodies

/-- **The five bodies of the working model keep the declaration numbers.** -/
theorem bodiesKeepX_m3Bodies (fe : EnvV) : BodiesKeepX (m3Bodies fe) where
  whnfCore := fun e _ hK c d i => kExtKeep_whnfCoreBodyH hK fe e c d i
  whnf := fun e _ hK d i => kExtKeep_whnfBodyH hK fe kExtKeep_instLevelParamsH e d i
  infer := fun e _ hK d i => kExtKeep_inferB fe kExtKeep_instLevelParamsH e hK d i
  inferIO := fun e _ hK d i => kExtKeep_inferIOB fe kExtKeep_instLevelParamsH e hK d i
  defeq := fun e _ hK d a b => kExtKeep_defeqBodyB hK fe e d a b
  inferW := fun e _ hK d i _ => kExtKeep_bind (kExtKeep_inferB fe kExtKeep_instLevelParamsH e hK d i) (fun _ => kExtKeep_pure _)

/-- **The knot of the working model declares nothing**, at every level and in both towers. -/
theorem knotKeepsX_m3 (fe : EnvV) (f : Nat) (e : Bool) :
    KnotKeepsX (knotH fe (m3Bodies fe) f e) :=
  knotH_keepsX fe (bodiesKeepX_m3Bodies fe) f e

end ConLecheX86.Prove.F11.BelowKeep.Bodies
