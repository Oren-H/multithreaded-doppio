import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Models.AliasM3

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore

namespace ConLecheX86.Prove.F11.BelowKeep.DefeqMk

/-- `M3c.kExtKeep_mkNatLitH` at the alias `M3c.mkNatLitHMk`. -/
theorem kExtKeep_mkNatLitHMk (n : Nat) : KExtKeep (mkNatLitHMk n) := by
  unfold mkNatLitHMk ConLecheX86.Model.mkEMk
  exact kExtKeep_liftW (fun st a st' hi => IndRouteMk.internMk_extTop hi)

theorem kExtKeep_natPredH?Mk (fe : EnvV) (e : H) : KExtKeep (natPredH?Mk fe e) := by
  unfold natPredH?Mk
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kExtKeep_bind (kExtKeep_mkNatLitHMk _) (fun _ => kExtKeep_pure _)
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun _ => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
      split
      · split
        · exact kExtKeep_pure _
        · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

end ConLecheX86.Prove.F11.BelowKeep.DefeqMk
