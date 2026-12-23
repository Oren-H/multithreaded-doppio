import ConLecheX86.Prove.F11.BelowKeep.M3a
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Models.AliasSites

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.M3a

namespace ConLecheX86.Prove.F11.BelowKeep.M3aMk

/-- **`Red.mkEMk` extends the store**. -/
theorem kExtKeep_Red_mkEMk (v : NodeE) : KExtKeep (Red.mkEMk v) := by
  unfold Red.mkEMk; exact kExtKeep_runW (fun _ _ _ hi => IndRouteMk.internMk_extTop hi)

/-- **`Red.natLitToCtorMk`**: `Nat.zero`, or `Nat.succ` applied to the literal below. -/
theorem kExtKeep_Red_natLitToCtorMk (n : Nat) : KExtKeep (Red.natLitToCtorMk n) := by
  unfold Red.natLitToCtorMk
  split
  · exact kExtKeep_Red_const0 _
  · refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
    exact kExtKeep_bind (kExtKeep_Red_mkEMk _) (fun _ => kExtKeep_Red_mkApp _ _)

end ConLecheX86.Prove.F11.BelowKeep.M3aMk

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
