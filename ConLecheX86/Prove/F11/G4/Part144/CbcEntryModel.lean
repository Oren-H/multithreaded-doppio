import ConLecheX86.M4b.Proof.ClassRead
import ConLecheX86.Prove.F11.Tier

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G4.Part144.EntryModel

set_option autoImplicit false

/-! ## The read, at any state with a law -/

section Generic

variable {σ : Type} [IndCtx σ] [IndLaw σ]

end Generic

/-! ## At a tier -/

/-- M4b's law at a tier with an empty invariant: only
`store_set` is used. -/
@[instance_reducible] def emptyLaw_w90 (T : TierI) : @IndLaw RState T.I :=
  letI : IndCtx RState := T.I
  @IndLaw.mk RState T.I (fun _ _ _ _ => False)
    { infer := fun _ hk => False.elim hk
      ensureSort := fun _ hk => False.elim hk
      defeq := fun _ hk => False.elim hk
      whnf := fun _ hk => False.elim hk
      isEquivL := fun hk => False.elim hk
      leqL := fun hk => False.elim hk
      ccv := fun _ hk => False.elim hk
      store_set := fun s st => by rw [T.setStore_eq, T.store_eq]
      store_bump := fun s => T.store_bumpGen s
      bump := fun hk => False.elim hk
      wf := fun hk => False.elim hk
      ctx := fun hk => False.elim hk
      base := fun hk => False.elim hk
      view := fun hk => False.elim hk
      res := fun hk => False.elim hk
      grow := fun hk _ _ => False.elim hk
      kept := fun hk _ _ _ _ => False.elim hk
      recs := fun hk => False.elim hk }

end ConLecheX86.Prove.F11.G4.Part144.EntryModel
