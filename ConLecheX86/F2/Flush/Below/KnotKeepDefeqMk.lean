import ConLecheX86.Prove.F11.KnotKeepDefeq
import ConLecheX86.F2.Models.AliasM3
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockDeclMk

open Kraken.X64

set_option autoImplicit false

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

namespace ConLecheX86.Prove.F11.KnotKeepDefeqMk

theorem kDeclKeep_mkEMk (v : NodeE) : KDeclKeep (mkEMk v) := by
  unfold mkEMk
  exact kDeclKeep_liftW (fun st a st' hi => ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk.internMk_flags hi)

theorem kDeclKeep_mkNatLitHMk (n : Nat) : KDeclKeep (mkNatLitHMk n) := by
  unfold mkNatLitHMk; exact kDeclKeep_mkEMk _

theorem kDeclKeep_natPredH?Mk (fe : EnvV) (e : H) : KDeclKeep (natPredH?Mk fe e) := by
  unfold natPredH?Mk
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kDeclKeep_bind (kDeclKeep_mkNatLitHMk _) (fun _ => kDeclKeep_pure _)
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun _ => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
      split
      · split
        · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

end ConLecheX86.Prove.F11.KnotKeepDefeqMk
