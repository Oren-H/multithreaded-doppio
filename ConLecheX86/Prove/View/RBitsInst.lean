import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.View.RBitsCtx
import ConLecheX86.M3k.Install
import ConLecheX86.Prove.Env.BlockView

open Kraken.X64

namespace ConLecheX86.Prove.View

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link ConLecheX86.Link.Kept

/-- **The table's invariant from an `RBase` witness** at a view without overlay: `EnvOKV`'s decode and find,
`DeclRes` for the declaration words, `LitRes` for the literal bits. -/
theorem envOK_of_parts {st : Store} {E : EnvT} {wk : Wk} {P : Env} (hv : EnvOKV st (EnvV.ofT E wk) P)
    (hd : DeclRes st P) (hl : LitRes st P) : EnvOK st E P := by
  have hfind : ∀ n N, st.decodeN n = some N → (E.findH st n).bind st.decCI = P.find? N :=
    fun n N hN => by
      have := hv.find n N hN
      simpa [EnvV.findV, EnvV.ofT] using this
  refine ⟨?_, hfind, ?_, hl.nat, hl.str⟩
  · have h := hv.decode
    cases hE : E.decode st with
    | none => simp [EnvV.decode, EnvV.ofT, hE] at h
    | some env =>
      obtain ⟨cs, ts⟩ := env
      simp [EnvV.decode, EnvV.ofT, hE] at h
      cases h
      rfl
  · intro n hn
    obtain ⟨N, hN, hs⟩ := hd n hn
    have hf := hfind n N hN
    cases hc : E.findH st n with
    | none =>
      rw [hc] at hf
      rw [← hf] at hs
      simp at hs
    | some c =>
      rw [hc] at hf
      rw [← hf] at hs
      exact ⟨N, c, hN, rfl, by simpa using hs⟩

/-- **One install keeps the R base**, at the view of the pushed table: the new name was not declared, so every
lookup of the old environment is one of the new. -/
theorem RBase.install {st : Store} {E : EnvT} {wk : Wk} {c : CInfoH} {ci : ConstantInfo} (hwf : st.WF)
    (h : RBase st (EnvV.ofT E wk)) (hci : st.decCI c = some ci) (hun : st.declOf c.cv.name = 0) :
    RBase (installStore st E wk c) (EnvV.ofT (E.pushConst st c).2 wk) := by
  obtain ⟨P, hv, hr, hd, hl⟩ : ∃ P, EnvOKV (st.withCtx []) (EnvV.ofT E wk) P ∧ Store.ResOK P (st.withCtx []) ∧ DeclRes (st.withCtx []) P ∧
      LitRes (st.withCtx []) P := h
  obtain ⟨ci, hci⟩ := decCI_some [] hwf hci
  have hwf := wf_withCtx hwf []
  have hun : (st.withCtx []).declOf c.cv.name = 0 := hun
  have hst : (installStore st E wk c).withCtx [] = installStore (st.withCtx []) E wk c := by
    unfold installStore; split <;> rfl
  unfold RBase
  rw [hst, show (E.pushConst st c).2 = (E.pushConst (st.withCtx []) c).2 from rfl]
  generalize st.withCtx [] = st at hv hr hd hl hci hwf hun ⊢
  have hok : EnvOK st E P := envOK_of_parts hv hd hl
  have hfr : P.find? ci.name = none := by
    have h1 := hok.find c.cv.name ci.name (EnvGrow.decCI_name hci)
    have h2 : E.findH st c.cv.name = none := by
      unfold EnvT.findH
      rw [hun]
    rw [h2] at h1
    simpa using h1.symm
  obtain ⟨-, hres, hok', hv', -, -⟩ := installH_store_spec' (wk := wk) hwf hok hv.wk hr hci hfr
  refine ⟨_, hv', ResOK.mono hres ?_, EnvOK.declRes hok', EnvOK.litRes hok'⟩
  intro N x hx
  rw [Install.find?_cons]
  split
  · next he =>
    rw [← he, hfr] at hx
    cases hx
  · exact hx

/-- The appended tables decode, as a list. -/
theorem mapM_decPT {st : Store} : ∀ {Q : List ProjTableH}, (∀ t ∈ Q, (st.decPT t).isSome = true) →
    ∃ qs, Q.mapM st.decPT = some qs
  | [], _ => ⟨[], by simp⟩
  | t :: Q, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h t (by simp))
    obtain ⟨ys, hys⟩ := mapM_decPT (Q := Q) (fun t' ht' => h t' (by simp [ht']))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- **Appending projection tables keeps the R base**: lookups and the literal flags read the constants only. -/
theorem RBase.appendTables {st : Store} {E : EnvT} {wk : Wk} {Q : List ProjTableH}
    (hwf : st.WF) (h : RBase st (EnvV.ofT E wk)) (hQ : ∀ t ∈ Q, (st.decPT t).isSome = true) :
    RBase st (EnvV.ofT { E with tables := E.tables ++ Q.toArray } wk) := by
  obtain ⟨P, hv, hr, hd, hl⟩ : ∃ P, EnvOKV (st.withCtx []) (EnvV.ofT E wk) P ∧ Store.ResOK P (st.withCtx []) ∧ DeclRes (st.withCtx []) P ∧
      LitRes (st.withCtx []) P := h
  have hQ : ∀ t ∈ Q, ((st.withCtx []).decPT t).isSome = true := fun t ht => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hQ t ht)
    obtain ⟨y', hy'⟩ := decPT_some [] hwf hy
    rw [hy']; rfl
  unfold RBase
  generalize st.withCtx [] = st at hv hr hd hl hQ ⊢
  have hok := envOK_of_parts hv hd hl
  obtain ⟨qs, hqs⟩ := mapM_decPT hQ
  have hd0 := hok.decode
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hd0
  obtain ⟨cs, hcs, ts, hts, rfl⟩ := hd0
  have hok' : EnvOK st { E with tables := E.tables ++ Q.toArray } ⟨cs.reverse, (ts ++ qs).reverse⟩ :=
    { decode := by simp [EnvT.decode, List.mapM_append, hcs, hts, hqs]
      find := hok.find
      word := hok.word
      natRes := hok.natRes
      strRes := hok.strRes }
  exact ⟨_, Install.envOKV_ofT hok' hv.wk, ResOK.mono hr (fun _ _ hx => hx), EnvOK.declRes hok',
    EnvOK.litRes hok'⟩

/-- The fold of `RBase.install` over a block: the store only grows, and the R base holds at the table after. -/
theorem instAll_rbase (wk : Wk) : ∀ (L : List CInfoH) (st : Store) (E : EnvT),
    st.WF → RBase st (EnvV.ofT E wk) → ConLecheX86.Prove.Env.Block.Fresh st L →
    (∀ c ∈ L, (st.decCI c).isSome = true) →
    st.Ext (ConLecheX86.Prove.Env.Block.instAll wk L (st, E)).1 ∧ (ConLecheX86.Prove.Env.Block.instAll wk L (st, E)).1.WF ∧
      RBase (ConLecheX86.Prove.Env.Block.instAll wk L (st, E)).1
        (EnvV.ofT (ConLecheX86.Prove.Env.Block.instAll wk L (st, E)).2 wk)
  | [], st, _, hwf, h, _, _ => ⟨Store.Ext.refl st, hwf, h⟩
  | c :: L, st, E, hwf, h, hfr, hL => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hL c (by simp))
    have hun : st.declOf c.cv.name = 0 := hfr.undecl c (by simp)
    have hm : st.MetaOnly (installStore st E wk c) := by
      unfold installStore
      split <;> rfl
    have hx : st.Ext (installStore st E wk c) := (Kept.meta_ext hm).1
    have hwf1 : (installStore st E wk c).WF := Kept.meta_WF hwf hm
    have hdecl : (installStore st E wk c).decl = (st.setDecl c.cv.name (E.consts.size + 1)).decl := by
      unfold installStore
      split <;> rfl
    have hnd := hfr.nodup
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr1 : ConLecheX86.Prove.Env.Block.Fresh (installStore st E wk c) L := by
      refine ⟨fun c' hc' => ?_, hnd.2, fun c' hc' => ?_⟩
      · obtain ⟨v, hv⟩ := hfr.names c' (by simp [hc'])
        exact ⟨v, hx.node? hv⟩
      · rw [EnvGrow.declOf_eq hdecl, Install.declOf_setDecl]
        have hne : c'.cv.name ≠ c.cv.name := fun he => hnd.1 (List.mem_map.mpr ⟨c', hc', he⟩)
        simp only [hne, ↓reduceIte]
        exact hfr.undecl c' (by simp [hc'])
    have hL1 : ∀ c' ∈ L, ((installStore st E wk c).decCI c').isSome = true := fun c' hc' => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hL c' (by simp [hc']))
      rw [ConLecheX86.Link.decCI_ext hx hy]
      rfl
    have hfold : ConLecheX86.Prove.Env.Block.instAll wk (c :: L) (st, E) =
        ConLecheX86.Prove.Env.Block.instAll wk L (installStore st E wk c, (E.pushConst st c).2) := rfl
    obtain ⟨hx2, hw2, h2⟩ := instAll_rbase wk L (installStore st E wk c) (E.pushConst st c).2 hwf1
      (RBase.install hwf h hci hun) hfr1 hL1
    rw [hfold]
    exact ⟨Store.Ext.trans hx hx2, hw2, h2⟩

/-- **The R base after the installs of a block and its tables** (`InstBridge.inst`'s `res`): at the table
`Block.envAfter`, from the R base before, the store's well-formedness, `Block.Fresh` and the decodes of the
block's constants and tables in the store before. -/
theorem RBase.instAll {st : Store} {E : EnvT} {wk : Wk} {L : List CInfoH} {Q : List ProjTableH}
    (hwf : st.WF) (h : RBase st (EnvV.ofT E wk)) (hfr : ConLecheX86.Prove.Env.Block.Fresh st L)
    (hL : ∀ c ∈ L, (st.decCI c).isSome = true) (hQ : ∀ t ∈ Q, (st.decPT t).isSome = true) :
    RBase (ConLecheX86.Prove.Env.Block.instAll wk L (st, E)).1
      (EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter wk st E L Q) wk) := by
  obtain ⟨hx, hw1, h1⟩ := instAll_rbase wk L st E hwf h hfr hL
  have hQ' : ∀ t ∈ Q, ((ConLecheX86.Prove.Env.Block.instAll wk L (st, E)).1.decPT t).isSome = true :=
    fun t ht => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hQ t ht)
      rw [ConLecheX86.Link.decPT_ext hx hy]
      rfl
  exact RBase.appendTables hw1 h1 hQ'

end ConLecheX86.Prove.View
