import ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP
import ConLecheX86.F2.Models.Head.ProjOne

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepIota
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Hand.Model.ProjLazy

open ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP

namespace ConLecheX86.Hand.Prove.F11.KnotKeepProjOne

/-- `oneWalkH`: reads only. -/
theorem kDeclKeep_oneWalkH (fe : EnvV) (h f : Handle) : KDeclKeep (oneWalkH fe h f) := by
  unfold oneWalkH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view _)) (fun _ => ?_)
    split
    · exact kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_pure _

end ConLecheX86.Hand.Prove.F11.KnotKeepProjOne
