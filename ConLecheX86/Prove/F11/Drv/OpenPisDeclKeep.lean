import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.DeclKeepA (DK)

variable (T : TierI)

/-- **`openPisAtFvarsF` keeps the three store numbers at every tier**, with no hypothesis. This is the
hypothesis `h_opf` / `hop` of the declkeep files. -/
theorem dk_openPisAtFvarsF : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i) := by
  intro n e i σ v σ' h
  have hk := @ConLecheX86.Prove.F11.EnvKeepRead.declKeep_openPisAtFvarsF RState T.I (ConLecheX86.Prove.F11.Blk.ReadBlockDecl.stLaws_T T) n e i σ σ' v h
  rwa [T.store_eq, T.store_eq] at hk

end ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
