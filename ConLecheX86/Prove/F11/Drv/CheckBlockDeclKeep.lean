import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.DgenDeclKeepC
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.M4b.Proof.Install

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.DeclKeepA (DK)

/-- **`unwrapOr` keeps the words**: on `some` it is a `pure`, on `none` a `fail`. -/
theorem dk_unwrapOr {α : Type} (o : Option α) (e : CheckError) :
    DK (unwrapOr (σ := RState) o e) := by
  unfold unwrapOr
  cases o with
  | none => exact DK.fail _
  | some a => exact DK.pure _

@[instance_reducible] private def tierLaw (T : TierI) : @ConLecheX86.Link.Ind.IndLaw RState T.I :=
  letI : IndCtx RState := T.I
  { KOK := fun _ _ _ _ => False
    spec := by
      constructor <;> intros <;>
        first
          | (rw [T.setStore_eq, T.store_eq])
          | exact T.store_bumpGen _
          | exact False.elim (by assumption) }

theorem dk_blockIsRec (T : TierI) (p : BlockShape) : DK (@blockIsRec RState T.I p) := by
  intro σ v σ' h
  obtain rfl := @ConLecheX86.Link.Ind.blockIsRec_state RState T.I (tierLaw T) p σ σ' v h
  rfl

end ConLecheX86.Prove.F11.Drv.DeclKeep
