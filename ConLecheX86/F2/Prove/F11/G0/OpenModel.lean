-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.Proof.Facts.Run
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Model2.Repair3
import ConLecheX86.F2.Model2.Memo3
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
          let fv ← internFVarEF2 i d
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
    (h2 : (internFVarEF2 j d : AM σ Handle) s1 = .ok (fv, s2)) :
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
    (h2 : (internFVarEF2 j d : AM σ Handle) s1 = .ok (fv, s2)) :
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
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
  have hden := Link.decodeE_isSome_of_view hwf hv
  obtain ⟨hwf', hX, hr, -⟩ := Link.Rerun.instantiateListFastSh_RRF2 (Link.Ind.hI (σ := σ)).store_set _ _ _ _ s s' r hwf
    ⟨Or.inr hden, by simpa [Link.Rerun.DecL] using has⟩ hrun
  refine ⟨hwf', hX, ?_⟩
  rcases hr with ⟨-, rfl⟩ | hr
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
    rw [Link.decodeE_ext hX hE]; rfl
  · exact hr

/-- **`st_mk_fvar`'s model result**: the store well formed and grown, the fvar decoding, its index and its handle
below `2^32`. -/
theorem fv_facts {s s' : σ} {k ty h : Nat}
    (hwf : (IndCtx.store s).WF) (hty : ((IndCtx.store s).viewE? ty).isSome)
    (hrun : (internFVarEF2 k ty : AM σ Handle) s = .ok (h, s')) :
    (IndCtx.store s').WF ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
      ((IndCtx.store s').decodeE h).isSome ∧ k < 2 ^ 32 ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hty
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (Link.decodeE_isSome_of_view hwf hv)
  obtain ⟨hk, hrun⟩ := Link.Ind.internFVarE_invF2 hrun
  obtain ⟨hwf', hX, hd, -⟩ := Link.Rerun.intern_RRF2 (Link.Ind.hI (σ := σ)).store_set (.e (.fvar k ty)) s s' h hwf
    (by simp only [Store.KidsOK, hT, Option.isSome_some]) hrun
  have hv' : (IndCtx.store s').viewE? h = some (.fvar k ty) := Link.viewE_of_node hd
  exact ⟨hwf', hX, Link.decodeE_isSome_of_view hwf' hv', Nat.lt_trans hk (by decide), lt32_of_view hwf' (by rw [hv']; rfl)⟩

/-- The variable that the block's maker made is the node of its number. -/
theorem fv_view {s s' : σ} {k ty h : Nat}
    (hwf : (IndCtx.store s).WF) (hty : ((IndCtx.store s).viewE? ty).isSome)
    (hrun : (internFVarEF2 k ty : AM σ Handle) s = .ok (h, s')) : (IndCtx.store s').viewE? h = some (.fvar k ty) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hty
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (Link.decodeE_isSome_of_view hwf hv)
  obtain ⟨-, -, hd, -⟩ := Link.Rerun.intern_RRF2 (Link.Ind.hI (σ := σ)).store_set (.e (.fvar k ty)) s s' h hwf
    (by simp only [Store.KidsOK, hT, Option.isSome_some]) (Link.Ind.internFVarE_invF2 hrun).2
  exact Link.viewE_of_node hd

/-- **The raw loop's result, whatever is open**: the store well formed and grown, `n` variables whose types decode, the handles of the array and the rest
decoding. -/
theorem raw_live : ∀ (n : Nat) {acc : Array Handle} {h i : Nat} {s s' : σ} {fvs : List Handle} {acc' : Array Handle} {e : Handle},
    (IndCtx.store s).WF → ((IndCtx.store s).decodeE h).isSome → (∀ a ∈ acc.toList, ((IndCtx.store s).decodeE a).isSome) →
    (openPisRawGoShF2 acc n h i : AM σ _) s = .ok (some (fvs, acc', e), s') →
    (IndCtx.store s').WF ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧ fvs.length = n ∧
      (∀ f ∈ fvs, ∃ j ty, (IndCtx.store s').viewE? f = some (.fvar j ty) ∧ ((IndCtx.store s').decodeE ty).isSome) ∧
      (∀ a ∈ acc'.toList, ((IndCtx.store s').decodeE a).isSome) ∧ ((IndCtx.store s').decodeE e).isSome
  | 0, acc, h, i, s, s', fvs, acc', e, hwf, hd, ha, hrun => by
    rw [raw_zero] at hrun
    obtain ⟨he, rfl⟩ := Link.Ind.AM.pure_ok hrun
    cases he
    exact ⟨hwf, Store.Ext.refl _, rfl, fun f hf => (nomatch hf), ha, hd⟩
  | n + 1, acc, h, i, s, s', fvs, acc', e, hwf, hd, ha, hrun => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (view_of_decode hd)
    by_cases ht : Link.Ind.Facts.ExprOpsAux.tagV v = .forallE
    case neg =>
      rw [raw_not_pi hv ht] at hrun
      cases hrun
    obtain ⟨dom, body, rfl⟩ : ∃ dom body, v = .forallE dom body := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [Link.Ind.Facts.ExprOpsAux.tagV])
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hd
    obtain ⟨et, eb, -, hdom, hbody⟩ := Link.Ind.Facts.ExprOpsAux.dec_forallE hwf hv hE
    rw [raw_succ, run_bind (tag_run hv)] at hrun
    have hb : (Link.Ind.Facts.ExprOpsAux.tagV (.forallE dom body) == ETag.forallE) = true := rfl
    simp only [hb, ↓reduceIte] at hrun
    rw [run_bind (view_run hv)] at hrun
    dsimp only at hrun
    obtain ⟨d, s1, h1, hrun⟩ := Link.Ind.AM.bind_ok hrun
    obtain ⟨fv, s2, h2, hrun⟩ := Link.Ind.AM.bind_ok hrun
    obtain ⟨o, s3, h3, hrun⟩ := Link.Ind.AM.bind_ok hrun
    obtain ⟨w1, x1, d1⟩ := il_facts (as := acc.toList) hwf (Option.isSome_iff_exists.2 (Option.isSome_iff_exists.1
      (view_of_decode (h := dom) (by rw [hdom]; rfl)))) ha (by simpa using h1)
    obtain ⟨w2, x2, d2, -, -⟩ := fv_facts w1 (view_of_decode d1) h2
    have hv2 := fv_view w1 (view_of_decode d1) h2
    have ext : ∀ {st st' : Store} {a : Handle}, st.Ext st' → (st.decodeE a).isSome → (st'.decodeE a).isSome := by
      intro st st' a hx ha
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ha
      rw [Link.decodeE_ext hx hy]; rfl
    rcases o with _ | ⟨fvs1, acc1, e1⟩
    · obtain ⟨he, -⟩ := Link.Ind.AM.pure_ok hrun
      cases he
    · obtain ⟨he, rfl⟩ := Link.Ind.AM.pure_ok hrun
      cases he
      obtain ⟨w3, x3, hl, hf, hac, hee⟩ := raw_live n w2 (ext x2 (ext x1 (by rw [hbody]; rfl)))
        (by
          intro a hm
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact ext x2 (ext x1 (ha a hm))
          · exact d2) h3
      refine ⟨w3, (x1.trans x2).trans x3, by rw [List.length_cons, hl], ?_, hac, hee⟩
      intro f hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨i, d, x3.viewE? hv2, ext x3 (ext x2 d1)⟩
      · exact hf f hm

end Law

end ConLecheX86.F2.Prove.F11.G0.OpenModel
