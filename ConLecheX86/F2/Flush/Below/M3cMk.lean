import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Flush.Below.DefeqMk
import ConLecheX86.F2.Models.AliasM3

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c

namespace ConLecheX86.Prove.F11.BelowKeep.M3cMk

/-- `M3c.kExtKeep_reduceNatH` at the site form `M3c.reduceNatHMk`. -/
theorem kExtKeep_reduceNatHMk {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (e : H) :
    KExtKeep (M3c.reduceNatHMk K fe depth e) := by
  unfold M3c.reduceNatHMk
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v1 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · split
        · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_natLitV fe)) (fun _ => ?_)
          split
          · refine kExtKeep_bind (hK.whnf depth _) (fun w => ?_)
            refine kExtKeep_bind (kExtKeep_rawNatLitH fe w) (fun o => ?_)
            split
            · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
              split
              · exact kExtKeep_failE _
              · exact kExtKeep_bind (DefeqMk.kExtKeep_mkNatLitHMk _) (fun _ => kExtKeep_pure _)
            · exact kExtKeep_pure _
          · exact kExtKeep_pure _
        · exact kExtKeep_reduceByteH hK fe depth e
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
        split
        · exact kExtKeep_pure _
        · split
          · refine kExtKeep_bind (hK.whnf depth _) (fun w1 => ?_)
            refine kExtKeep_bind (kExtKeep_rawNatLitH fe w1) (fun o1 => ?_)
            split
            · refine kExtKeep_bind (hK.whnf depth _) (fun w2 => ?_)
              refine kExtKeep_bind (kExtKeep_rawNatLitH fe w2) (fun o2 => ?_)
              split
              · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
                split
                · exact kExtKeep_failE _
                · split
                  ·
                    split <;> (try split) <;>
                      first
                        | exact kExtKeep_failE _
                        | with_reducible exact kExtKeep_bind (kExtKeep_mkNatLitH _) (fun _ => kExtKeep_pure _)
                        | with_reducible exact kExtKeep_bind (DefeqMk.kExtKeep_mkNatLitHMk _) (fun _ => kExtKeep_pure _)
                  · refine kExtKeep_bind kExtKeep_lsNil (fun u => ?_)
                    exact kExtKeep_bind (kExtKeep_mkConstWk fe _ u) (fun _ => kExtKeep_pure _)
              · exact kExtKeep_pure _
            · exact kExtKeep_pure _
          · exact kExtKeep_reduceByteH hK fe depth e
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

end ConLecheX86.Prove.F11.BelowKeep.M3cMk
