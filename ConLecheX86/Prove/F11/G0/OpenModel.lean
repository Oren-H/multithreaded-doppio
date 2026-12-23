import ConLecheX86.M4b.Proof.Facts.Run
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.F11.WalkArena

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G0.OpenModel

section Pure

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
/-- A bind whose first part runs `.ok`. -/
theorem run_bind {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s1 : σ} {a : α}
    (h : x s = .ok (a, s1)) : (x >>= f) s = f a s1 := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

/-- The tag of a node, as a run. -/
theorem tag_run {h : Handle} {s : σ} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (tagOf h : AM σ ETag) s = .ok (Link.Ind.Facts.ExprOpsAux.tagV v, s) := by
  rw [Link.Ind.Facts.ExprOpsAux.tagOf_apply, hv]

/-- The view of a node, as a run. -/
theorem view_run {h : Handle} {s : σ} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (view h : AM σ NodeE) s = .ok (v, s) := by
  rw [Link.Ind.Facts.ExprOpsAux.view_apply, hv]

end Pure

/-! ## The callees' results, from the model (under `[IndLaw σ]`) -/

section Law

variable {σ : Type} [IndCtx σ] [Link.Ind.IndLaw σ]

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ ys, l.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h a (List.mem_cons_self))
    obtain ⟨ys, hys⟩ := mapM_some (l := l) (fun b hb => h b (List.mem_cons_of_mem a hb))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- A handle that is an expression node of a well-formed store is below `2^32`. -/
theorem lt32_of_view {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewE? h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have h1 := hwf.span h ent he
  have := hwf.top_le
  have := hwf.cap_le
  have := ConLecheX86.Prove.F11.words_e_ge v
  rw [hn] at h1
  obtain ⟨-, h2⟩ := h1
  have h3 : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd h (Node.e v).words) st.top := h2
  show @LT.lt Nat instLTNat h (2 ^ 32)
  omega

/-- A handle that decodes in a well-formed store is an expression node. -/
theorem view_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : (st.viewE? h).isSome :=
  ConLecheX86.Prove.F11.viewE_of_decodeE hd

end Law

end ConLecheX86.Prove.F11.G0.OpenModel
