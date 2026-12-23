import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.M4b.Proof.Install

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

/-- **`unwrapOr` keeps the words**: on `some` it is a `pure`, on `none` a `fail`. -/
theorem dkx_unwrapOr {α : Type} (o : Option α) (e : CheckError) :
    DKX (unwrapOr (σ := RState) o e) := by
  unfold unwrapOr
  cases o with
  | none => exact DKX.fail _
  | some a => exact DKX.pure _

@[instance_reducible] private def tierLaw (T : TierI) : @ConLecheX86.Link.Ind.IndLaw RState T.I :=
  letI : IndCtx RState := T.I
  { KOK := fun _ _ _ _ => False
    spec := by
      constructor <;> intros <;>
        first
          | (rw [T.setStore_eq, T.store_eq])
          | exact T.store_bumpGen _
          | exact False.elim (by assumption) }

theorem dkx_blockIsRec (T : TierI) (p : BlockShape) : DKX (@blockIsRec RState T.I p) := by
  intro σ v σ' h
  obtain rfl := @ConLecheX86.Link.Ind.blockIsRec_state RState T.I (tierLaw T) p σ σ' v h
  rfl

theorem dkx_checkBlockQ (T : TierI) (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH)
    (p₀ : BlockShape)
    (h_rm : ∀ ms, DKX (@reduceMembers RState T.I mode fe p₀.nP ms))
    (h_pass : ∀ p isRec, DKX (@checkBlockPass RState T.I mode fe p isRec))
    (h_bt : ∀ p ms, DKX (@blockTables RState T.I p ms))
    (h_tl : ∀ q Q, DKX (@checkBlockTail RState T.I mode block q Q))
    (h_bump : ∀ n, DKX (@bumpLGenN RState T.I n)) :
    DKX (@checkBlockQ RState T.I mode fe block p₀) := by
  unfold checkBlockQ
  refine DKX.ite (DKX.fail _) ?_
  refine DKX.bind (dkx_pinBoolTrue T) (fun bt => ?_)
  refine DKX.bind (dkx_pinBoolFalse T) (fun bf => ?_)
  refine DKX.ite (DKX.fail _) ?_
  refine DKX.bind (h_rm _) (fun ms => ?_)
  refine DKX.bind (DKX.pure _) (fun _ => ?_)
  refine DKX.bind (dkx_blockIsRec T _) (fun isRec => ?_)
  refine DKX.bind (h_pass _ _) (fun q => ?_)
  refine DKX.bind (h_bt _ _) (fun o => ?_)
  refine DKX.bind (dkx_unwrapOr _ _) (fun Q => ?_)
  refine DKX.bind (h_tl _ _) (fun fe₃ => ?_)
  exact DKX.bind (h_bump _) (fun _ => DKX.pure _)

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
