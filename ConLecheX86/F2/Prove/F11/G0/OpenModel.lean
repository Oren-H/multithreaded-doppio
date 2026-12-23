import ConLecheX86.M4b.Proof.Facts.Run
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G0.OpenModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G0.OpenModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.OpenModel (run_bind tag_run view_run mapM_some lt32_of_view view_of_decode)

section Pure

variable {σ : Type} [IndCtx σ]

/-- The rest of `openPisAtFvarsFF2` from the raw loop's state `acc k cur j`: the raw loop, then the residual's
instantiate; the handles in `acc` in front of the list. -/
noncomputable def openTail (acc : Array Handle) (k : Nat) (cur : Handle) (j : Nat) :
    AM σ (Option (List Handle × Handle)) := do
  match ← openPisRawGoShF2 acc k cur j with
  | some (fvs, acc', r) => pure (some (acc.toList ++ fvs, ← instantiateListFastShF2 coreWalkFuel r acc' 0))
  | none => pure none

/-- `openPisAtFvarsFF2` is `openTail` from the empty list. -/
theorem open_eq_tail (n e i : Nat) : (openPisAtFvarsFF2 n e i : AM σ _) = openTail #[] n e i := rfl

/-- The raw loop at `0`. -/
theorem raw_zero (acc : Array Handle) (h : Handle) (i : Nat) :
    (openPisRawGoShF2 acc 0 h i : AM σ _) = pure (some ([], acc, h)) := rfl

/-- The raw loop at `n + 1`. -/
theorem raw_succ (acc : Array Handle) (n : Nat) (h : Handle) (i : Nat) :
    (openPisRawGoShF2 acc (n + 1) h i : AM σ _) = (do
      if (← tagOf h) == ETag.forallE then
        match ← view h with
        | .forallE dom body => do
          let d ← instantiateListFastShF2 coreWalkFuel dom acc 0
          let fv ← internEF2 (.fvar i d)
          match ← openPisRawGoShF2 (acc.push fv) n body (i + 1) with
          | some (fvs, acc', e) => pure (some (fv :: fvs, acc', e))
          | none => pure none
        | _ => pure none
      else pure none) := rfl

/-- **At `k = 0`**: the residual's instantiate. -/
theorem tail_zero {acc : Array Handle} {cur : Handle} {j : Nat} {s s' : σ} {r : Handle}
    (h : (instantiateListFastShF2 coreWalkFuel cur acc 0 : AM σ Handle) s = .ok (r, s')) :
    openTail acc 0 cur j s = .ok (some (acc.toList, r), s') := by
  unfold openTail
  rw [raw_zero]
  have e : ((pure (some ([], acc, cur)) : AM σ (Option (List Handle × Array Handle × Handle))) >>=
      (fun o => match o with
        | some (fvs, acc', r) => do
            let y ← instantiateListFastShF2 coreWalkFuel r acc' 0
            pure (some (acc.toList ++ fvs, y))
        | none => pure none)) s =
      (instantiateListFastShF2 coreWalkFuel cur acc 0 >>= fun y => pure (some (acc.toList ++ [], y))) s := rfl
  rw [e, run_bind h, List.append_nil]
  rfl

/-- The raw loop at a node whose tag is not `∀`: `none`, the state unchanged. -/
theorem raw_not_pi {acc : Array Handle} {k : Nat} {cur : Handle} {j : Nat} {s : σ} {v : NodeE}
    (hv : (IndCtx.store s).viewE? cur = some v) (ht : Link.Ind.Facts.ExprOpsAux.tagV v ≠ .forallE) :
    (openPisRawGoShF2 acc (k + 1) cur j : AM σ _) s = .ok (none, s) := by
  rw [raw_succ, run_bind (tag_run hv)]
  have hb : (Link.Ind.Facts.ExprOpsAux.tagV v == ETag.forallE) = false := by simpa using ht
  simp only [hb]
  rfl

/-- **A node whose tag is not `∀`**: `none`, the state unchanged. -/
theorem tail_not_pi {acc : Array Handle} {k : Nat} {cur : Handle} {j : Nat} {s : σ} {v : NodeE}
    (hv : (IndCtx.store s).viewE? cur = some v) (ht : Link.Ind.Facts.ExprOpsAux.tagV v ≠ .forallE) :
    openTail acc (k + 1) cur j s = .ok (none, s) := by
  unfold openTail
  rw [run_bind (raw_not_pi hv ht)]
  rfl

/-- The raw loop at a `∀ dom body` node: the two calls, then the rest. -/
theorem raw_pi {acc : Array Handle} {k : Nat} {cur : Handle} {j : Nat} {s s1 s2 : σ} {dom body d fv : Handle}
    (hv : (IndCtx.store s).viewE? cur = some (.forallE dom body))
    (h1 : (instantiateListFastShF2 coreWalkFuel dom acc 0 : AM σ Handle) s = .ok (d, s1))
    (h2 : (internEF2 (.fvar j d) : AM σ Handle) s1 = .ok (fv, s2)) :
    (openPisRawGoShF2 acc (k + 1) cur j : AM σ _) s =
      (openPisRawGoShF2 (acc.push fv) k body (j + 1) >>= fun o => match o with
        | some (fvs, acc', e) => pure (some (fv :: fvs, acc', e))
        | none => pure none) s2 := by
  rw [raw_succ, run_bind (tag_run hv)]
  have hb : (Link.Ind.Facts.ExprOpsAux.tagV (.forallE dom body) == ETag.forallE) = true := rfl
  simp only [hb, ↓reduceIte]
  rw [run_bind (view_run hv)]
  dsimp only
  rw [run_bind h1, run_bind h2]

/-- **At a `∀ dom body` node**: after the domain's instantiate (`d`) and the fvar's intern (`fv`), the rest from
`acc.push fv`, `body`, `j + 1`. -/
theorem tail_pi {acc : Array Handle} {k : Nat} {cur : Handle} {j : Nat} {s s1 s2 : σ} {dom body d fv : Handle}
    (hv : (IndCtx.store s).viewE? cur = some (.forallE dom body))
    (h1 : (instantiateListFastShF2 coreWalkFuel dom acc 0 : AM σ Handle) s = .ok (d, s1))
    (h2 : (internEF2 (.fvar j d) : AM σ Handle) s1 = .ok (fv, s2)) :
    openTail acc (k + 1) cur j s = openTail (acc.push fv) k body (j + 1) s2 := by
  unfold openTail
  have e1 : ∀ {α β : Type} (x : AM σ α) (f : α → AM σ β) (s : σ),
      (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := fun _ _ _ => rfl
  rw [e1, raw_pi hv h1 h2, e1, e1]
  generalize (openPisRawGoShF2 (acc.push fv) k body (j + 1) : AM σ _) s2 = o
  rcases o with err | ⟨_ | ⟨fvs, acc', r⟩, s3⟩
  · rfl
  · rfl
  · show (instantiateListFastShF2 coreWalkFuel r acc' 0 >>= fun y => pure (some (acc.toList ++ fv :: fvs, y))) s3 =
      (instantiateListFastShF2 coreWalkFuel r acc' 0 >>= fun y => pure (some ((acc.push fv).toList ++ fvs, y))) s3
    rw [Array.toList_push, List.append_assoc, List.singleton_append]

end Pure

/-! ## The callees' results, from the model (under `[IndLaw σ]`) -/

section Law

variable {σ : Type} [IndCtx σ] [Link.Ind.IndLaw σ]

/-- **`inst_list`'s model result**: the store well formed and grown, the answer decoding. -/
theorem il_facts {s s' : σ} {x r : Handle} {as : List Handle}
    (hwf : (IndCtx.store s).WF) (hx : ((IndCtx.store s).viewE? x).isSome)
    (has : ∀ a ∈ as, ((IndCtx.store s).decodeE a).isSome)
    (hrun : (instantiateListFastShF2 coreWalkFuel x as.toArray 0 : AM σ Handle) s = .ok (r, s')) :
    (IndCtx.store s').WF ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧ ((IndCtx.store s').decodeE r).isSome := by
  obtain ⟨xs, hxs⟩ := mapM_some has
  have hvec : Link.Ind.Facts.ExprOps.InstLVec (IndCtx.store s) as.toArray xs.reverse := by
    show as.toArray.toList.mapM (IndCtx.store s).decodeE = some xs.reverse.reverse
    rw [List.reverse_reverse]; simpa using hxs
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
  have hden := Link.decodeE_isSome_of_view hwf hv
  obtain ⟨hok', hX, -, hat⟩ := Link.Ind.Facts.ExprOps.instantiateListFast_runF2 ⟨hwf⟩ hvec hden hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
  exact ⟨hok'.wf, hX, by rw [hat E hE]; rfl⟩

/-- **`st_mk_fvar`'s model result**: the store well formed and grown, the fvar decoding, its index and its handle
below `2^32`. -/
theorem fv_facts {s s' : σ} {k ty h : Nat}
    (hwf : (IndCtx.store s).WF) (hty : ((IndCtx.store s).viewE? ty).isSome)
    (hrun : (internFVarEF2 k ty : AM σ Handle) s = .ok (h, s')) :
    (IndCtx.store s').WF ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
      ((IndCtx.store s').decodeE h).isSome ∧ k < 2 ^ 32 ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hty
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (Link.decodeE_isSome_of_view hwf hv)
  obtain ⟨hp, hd⟩ := Link.Ind.Facts.internFVarE_runF2 ⟨hwf⟩ hT hrun
  have hwf' := hp.ok.wf
  obtain ⟨ty', hv', -, -⟩ := Link.decodeE_fvar_inv hd
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv'
  have hfits := hwf'.fits h ent he
  rw [hn] at hfits
  have hk : k < 2 ^ 32 := by simpa [Node.fits] using hfits
  refine ⟨hwf', hp.ext, by rw [hd]; rfl, hk, lt32_of_view hwf' (by rw [hv']; rfl)⟩

end Law

end ConLecheX86.F2.Prove.F11.G0.OpenModel
