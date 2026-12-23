import ConLecheX86.Prove.F11.KnotKeepDefeq
import ConLecheX86.M4a.Real

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.Prove.F11.KnotKeepBodies

/-- **The five bodies of the working model keep the declaration numbers.** -/
theorem bodiesKeep_m3Bodies (fe : EnvV) : BodiesKeep (m3Bodies fe) where
  whnfCore := fun e _ hK c d i => kDeclKeep_whnfCoreBodyH hK fe e c d i
  whnf := fun e _ hK d i => kDeclKeep_whnfBodyH hK fe kDeclKeep_instLevelParamsH e d i
  infer := fun e _ hK d i => kDeclKeep_inferB fe kDeclKeep_instLevelParamsH e hK d i
  inferIO := fun e _ hK d i => kDeclKeep_inferIOB fe kDeclKeep_instLevelParamsH e hK d i
  defeq := fun e _ hK d a b => kDeclKeep_defeqBodyB hK fe e d a b
  inferW := fun e _ hK d i _ => kDeclKeep_bind (kDeclKeep_inferB fe kDeclKeep_instLevelParamsH e hK d i) (fun _ => kDeclKeep_pure _)

/-- **The knot of the working model declares nothing**, at every level and in both towers. -/
theorem knotKeeps_m3 (fe : EnvV) (f : Nat) (e : Bool) :
    KnotKeeps (knotH fe (m3Bodies fe) f e) :=
  knotH_keeps fe (bodiesKeep_m3Bodies fe) f e

end ConLecheX86.Prove.F11.KnotKeepBodies
