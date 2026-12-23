-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F7.KFacts
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLeche (PropWhen)

namespace ConLecheX86.Compose.Bridge

/-! ## A consequence rule with the callee's return registers in the post step -/

/-- **`Contract.Meets.refine` with the post step under the callee's `res`**: the caller's post may use what the
callee promises of the return registers. -/
theorem meets_refine_res [XHost] {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (Std.ExtHashMap.sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h)
    (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩
    hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩,
      hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## M4b's model: `formerResSortSh` and `formerZ` -/

section Model

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem fs_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem fs_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [IndCtx σ] in
theorem fs_bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [h]; rfl

/-- The tag a node view answers. -/
def fsTagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem fs_tagOf_ok {h : Handle} {s s' : σ} {t : ETag} (hr : (Ind.tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = fsTagV v := by
  have e : (Ind.tagOf h : AM σ ETag) s = match (IndCtx.store s).viewE? h with
      | some v => .ok (fsTagV v, s)
      | none => (failDanglingE : AM σ ETag) s := by
    unfold Ind.tagOf
    show (match (IndCtx.store s).viewE? h with
      | some (.bvar _) => pure .bvar
      | some (.fvar _ _) => pure .fvar
      | some (.sort _) => pure .sort
      | some (.const _ _) => pure .const
      | some (.app _ _) => pure .app
      | some (.lam _ _) => pure .lam
      | some (.forallE _ _) => pure .forallE
      | some (.letE _ _ _) => pure .letE
      | some (.natLit _) | some (.strLit _) => pure .lit
      | some (.proj _ _ _) => pure .proj
      | none => failDanglingE : AM σ ETag) s = _
    generalize (IndCtx.store s).viewE? h = o
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
  rw [e] at hr
  revert hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hr; exact nomatch hr
  | some v => intro hr; cases hr; exact ⟨rfl, v, rfl, rfl⟩

theorem fs_viewSort_apply (h : Handle) (s : σ) :
    (viewSort h : AM σ (Option Handle)) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.sort u) => some u | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with | some (.sort u) => pure (some u) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

/-- **A sort answered by `formerResSortSh` is the level of a sort node of the store.** -/
theorem frs_some {ty u : Handle} {s : σ} (h : formerResSortSh ty s = .ok (some u, s)) :
    ∃ pr, (IndCtx.store s).viewE? pr = some (.sort u) := by
  unfold formerResSortSh at h
  obtain ⟨pr, s1, -, h2⟩ := fs_bind_ok h
  obtain ⟨t, s2, h3, h4⟩ := fs_bind_ok h2
  obtain ⟨rfl, v, hv, rfl⟩ := fs_tagOf_ok h3
  by_cases ht : fsTagV v = .sort
  · obtain ⟨w, rfl⟩ : ∃ w, v = .sort w := by
      cases v <;> simp [fsTagV] at ht; exact ⟨_, rfl⟩
    rw [ite_eq_left (by rfl)] at h4
    obtain ⟨o, s3, h5, h6⟩ := fs_bind_ok h4
    rw [fs_viewSort_apply, hv] at h5
    cases h5
    obtain ⟨hw, rfl⟩ := fs_pure_ok h6
    cases hw
    exact ⟨pr, hv⟩
  · rw [ite_eq_right (by simpa using ht)] at h4
    obtain ⟨hw, -⟩ := fs_pure_ok h4
    exact nomatch hw

/-- The level of a sort node of a well-formed store decodes. -/
theorem fs_sort_level {st : Store} (hwf : st.WF) {pr u : Handle} (hv : st.viewE? pr = some (.sort u)) :
    (st.decodeL u).isSome := by
  have hn : st.node? pr = some (.e (.sort u)) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i v hn; cases hv; exact hn
    · exact nomatch hv
  obtain ⟨ent, he, hen⟩ : ∃ ent, st.nodes[pr]? = some ent ∧ ent.node = .e (.sort u) := by
    unfold Store.node? at hn
    cases h : st.nodes[pr]? with
    | none => rw [h] at hn; exact nomatch hn
    | some ent => rw [h] at hn; exact ⟨ent, rfl, by simpa using hn⟩
  have hd := hwf.decodes pr ent he
  rw [hen] at hd
  simp only [Store.Decodes] at hd
  rw [Store.decodeE.eq_def, hv] at hd
  simp only [below] at hd
  split at hd
  · simpa using hd
  · simp at hd

/-- **`formerZ` from `formerResSortSh`**: on a well-formed store, `formerZ cv` runs to the same state, and its
answer is never zero exactly when the machine's zero-ness code `zOf` of the sort is 0. -/
theorem formerZ_run {cv : CValH} {s : σ} {r : Option Handle} (hwf : (IndCtx.store s).WF)
    (h : formerResSortSh cv.type s = .ok (r, s)) :
    ∃ v, formerZ cv s = .ok (v, s) ∧ (v.isNever = true ↔ G0.zOf (IndCtx.store s) r = 0) := by
  cases r with
  | none =>
    refine ⟨.ifAllZero [], ?_, ?_⟩
    · unfold formerZ
      rw [fs_bind_run h]
      rfl
    · rw [ConLeche.PropWhen.isNever_iff]
      simp [G0.zOf]
  | some u =>
    obtain ⟨pr, hv⟩ := frs_some h
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (fs_sort_level hwf hv)
    refine ⟨ConLeche.Level.zeronessOf l, ?_, ?_⟩
    · unfold formerZ
      rw [fs_bind_run h]
      have hr : (readLevelM u : AM σ ConLeche.Level) s = .ok (l, s) := by
        unfold readLevelM
        have hg : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
        rw [fs_bind_run hg]
        show (match (IndCtx.store s).decodeL u with
          | some u => pure u
          | none => fail (.internal "arena: dangling level handle") : AM σ ConLeche.Level) s = _
        rw [hl]
        rfl
      show (readLevelM u >>= fun l => Pure.pure (ConLeche.Level.zeronessOf l) : AM σ PropWhen) s = _
      rw [fs_bind_run hr]
      rfl
    · simp only [G0.zOf, hl]
      exact (ConLecheX86.Prove.Lvl.Zeroness.zclass_eq_zero_iff l).symm

theorem zOf_le (st : Store) (r : Option Handle) : G0.zOf st r ≤ 2 := by
  unfold G0.zOf
  split
  · split
    · exact ConLecheX86.Prove.Lvl.Zeroness.zclass_le _
    · decide
  · decide

end Model

/-! ## The bridge -/

variable [XHost]

end ConLecheX86.Compose.Bridge
