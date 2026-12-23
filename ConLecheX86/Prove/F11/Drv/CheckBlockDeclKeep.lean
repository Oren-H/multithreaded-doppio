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

theorem dk_checkBlockQ (T : TierI) (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH)
    (p₀ : BlockShape)
    (h_rm : ∀ ms, DK (@reduceMembers RState T.I mode fe p₀.nP ms))
    (h_pass : ∀ p isRec, DK (@checkBlockPass RState T.I mode fe p isRec))
    (h_bt : ∀ p ms, DK (@blockTables RState T.I p ms))
    (h_tl : ∀ q Q, DK (@checkBlockTail RState T.I mode block q Q)) :
    DK (@checkBlockQ RState T.I mode fe block p₀) := by
  unfold checkBlockQ
  refine DK.ite (DK.fail _) ?_
  refine DK.bind (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrue T) (fun bt => ?_)
  refine DK.bind (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalse T) (fun bf => ?_)
  refine DK.ite (DK.fail _) ?_
  refine DK.bind (h_rm _) (fun ms => ?_)
  refine DK.bind (DK.pure _) (fun _ => ?_)
  refine DK.bind (dk_blockIsRec T _) (fun isRec => ?_)
  refine DK.bind (h_pass _ _) (fun q => ?_)
  refine DK.bind (h_bt _ _) (fun o => ?_)
  refine DK.bind (dk_unwrapOr _ _) (fun Q => ?_)
  refine DK.bind (h_tl _ _) (fun fe₃ => ?_)
  exact DK.bind (ConLecheX86.Prove.F11.DgenDeclKeepC.dk_bumpLGenN T _) (fun _ => DK.pure _)

end ConLecheX86.Prove.F11.Drv.DeclKeep
