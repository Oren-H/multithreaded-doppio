import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M2.FlushEnv
import ConLecheX86.M4a.Final
import ConLecheX86.M4a.Real

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Arms ConLecheX86.Link

namespace ConLecheX86.Link.Kept

/-! ## Renaming by the identity -/

theorem _root_.ConLecheX86.Model.CValH.mapH_id (cv : CValH) : cv.mapH id = cv := by
  cases cv; simp [CValH.mapH]

theorem _root_.ConLecheX86.Model.RecRuleFireH.mapH_id (f : RecRuleFireH) : f.mapH id = f := by
  cases f <;> simp [RecRuleFireH.mapH]

theorem _root_.ConLecheX86.Model.RecRuleH.mapH_id (r : RecRuleH) : r.mapH id = r := by
  cases r; simp [RecRuleH.mapH, RecRuleFireH.mapH_id]

theorem _root_.ConLecheX86.Model.RecRuleH.mapH_id_fun : RecRuleH.mapH id = id :=
  funext RecRuleH.mapH_id

theorem _root_.ConLecheX86.Model.IndCapsH.mapH_id (c : IndCapsH) : c.mapH id = c := by
  cases c; simp [IndCapsH.mapH]

theorem _root_.ConLecheX86.Model.CInfoH.mapH_id (c : CInfoH) : c.mapH id = c := by
  cases c <;> simp [CInfoH.mapH, CValH.mapH_id, IndCapsH.mapH_id, RecRuleH.mapH_id_fun]

theorem _root_.ConLecheX86.Model.CInfoH.mapH_id_fun : CInfoH.mapH id = id :=
  funext CInfoH.mapH_id

theorem _root_.ConLecheX86.Model.ProjTableH.mapH_id (t : ProjTableH) : t.mapH id = t := by
  cases t; simp [ProjTableH.mapH]

theorem _root_.ConLecheX86.Model.ProjTableH.mapH_id_fun : ProjTableH.mapH id = id :=
  funext ProjTableH.mapH_id

theorem _root_.ConLecheX86.Model.EnvT.mapH_id (E : EnvT) : E.mapH id = E := by
  cases E; simp [EnvT.mapH, CInfoH.mapH_id_fun, ProjTableH.mapH_id_fun]

/-- A name decode reads a node. -/
theorem node_of_decodeN {st : Store} {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    (st.node? h).isSome := by
  unfold Store.decodeN at hd
  cases hn : st.node? h with
  | none => simp [Store.viewN?, hn] at hd
  | some v => rfl

/-- A handle with a node is below the top. -/
theorem lt_top_of_node {st : Store} (hwf : st.WF) {h : Handle} (hn : (st.node? h).isSome) : h < st.top := by
  cases he : st.nodes[h]? with
  | none => simp [Store.node?, he] at hn
  | some ent => exact hwf.lt_top he

section Retop
variable {st : Store} (hwf : st.WF) (t c : Nat)
include hwf

theorem retop_decodeE_fun : (st.restrict (fun h => decide (h < st.top)) t c).decodeE = st.decodeE :=
  funext (retop_decodeE hwf t c)

theorem retop_decodeN_fun : (st.restrict (fun h => decide (h < st.top)) t c).decodeN = st.decodeN :=
  funext (retop_decodeN hwf t c)

theorem retop_decodeL_fun : (st.restrict (fun h => decide (h < st.top)) t c).decodeL = st.decodeL :=
  funext (retop_decodeL hwf t c)

/-- **Every decode kept**, at any set of handles. -/
theorem retop_decKept (K : Handle → Bool) :
    DecKept st (st.restrict (fun h => decide (h < st.top)) t c) K :=
  ⟨rfl, fun G h _ _ hx => (retop_decodeE (wf_withCtx hwf G) t c h).trans hx, fun h _ _ hx => (retop_decodeN hwf t c h).trans hx,
   fun h _ _ hx => (retop_decodeL hwf t c h).trans hx, fun h _ _ hx => (retop_decodeLs hwf t c h).trans hx⟩

theorem retop_renAt (h : Handle) : RenAt st (st.restrict (fun h => decide (h < st.top)) t c) id h :=
  ⟨fun _ hx => (retop_decodeE hwf t c h).trans hx, fun _ hx => (retop_decodeN hwf t c h).trans hx,
   fun _ hx => (retop_decodeL hwf t c h).trans hx⟩

theorem retop_decD (x : DeclH) : (st.restrict (fun h => decide (h < st.top)) t c).decD x = st.decD x := by
  have hE := retop_decodeE_fun hwf t c
  have hN := retop_decodeN_fun hwf t c
  have hL := retop_decodeL_fun hwf t c
  have hCV : (st.restrict (fun h => decide (h < st.top)) t c).decCV = st.decCV := by
    funext cv; simp only [Store.decCV, Store.decNs, hE, hN]
  have hFire : (st.restrict (fun h => decide (h < st.top)) t c).decFire = st.decFire := by
    funext f; cases f <;> simp only [Store.decFire, Store.decLs, Store.decEs, hE, hL]
  have hRule : (st.restrict (fun h => decide (h < st.top)) t c).decRule = st.decRule := by
    funext r; simp only [Store.decRule, hFire, hE, hN]
  have hCI : (st.restrict (fun h => decide (h < st.top)) t c).decCI = st.decCI := by
    funext ci
    cases ci <;> simp only [Store.decCI, Store.decCaps, Store.decNs, hCV, hE, hN, hRule]
  cases x <;> simp only [Store.decD, hCV, hE, hCI]

/-- **The environment table's invariant is kept** (`EnvOK.ren` at the identity renaming). -/
theorem retop_envOK {E : EnvT} {env : Env} (h : EnvOK st E env) :
    EnvOK (st.restrict (fun h => decide (h < st.top)) t c) E env := by
  have := EnvOK.ren (ρ := id) h (retop_decKept hwf t c (fun h => decide (h < st.top)))
    (fun n => restrict_declOf st _ t c n)
    (fun n N hN => by
      rw [retop_decodeN hwf t c n] at hN
      exact ⟨by simpa using lt_top_of_node hwf (node_of_decodeN hN), hN⟩)
    rfl rfl (fun _ _ x _ => retop_renAt hwf t c x) (fun _ _ x _ => retop_renAt hwf t c x)
  rwa [EnvT.mapH_id] at this

/-- **The view's invariant is kept** (no overlay). -/
theorem retop_envOKV {E : EnvT} {wk : Wk} {env : Env} (h : EnvOK st E env) (hw : WkOK st wk) :
    EnvOKV (st.restrict (fun h => decide (h < st.top)) t c) ⟨E, [], wk⟩ env := by
  have hE : EnvOK (st.restrict (fun h => decide (h < st.top)) t c) (E.mapH id) env := by
    rw [EnvT.mapH_id]; exact retop_envOK hwf t c h
  have := EnvOKV.ren hE hw (retop_decKept hwf t c (fun _ => true)) (fun _ => rfl)
  rwa [EnvT.mapH_id] at this

/-- **The R bits are kept.** -/
theorem retop_resOK {P : Env} (h : st.ResOK P) : (st.restrict (fun h => decide (h < st.top)) t c).ResOK P :=
  ResOK.of_kept h (retop_decKept hwf t c (fun _ => true)) (fun g hg => by
    rw [restrict_resBit, Bool.and_eq_true] at hg
    exact ⟨hg.2, rfl⟩)

/-- The names given are the same nodes there. -/
theorem retop_opened {l : List Handle} (h : OpenedOK st l) : OpenedOK (st.restrict (fun h => decide (h < st.top)) t c) l where
  len := h.len
  entry p v hp hv := by
    obtain ⟨T, hT⟩ := h.entry p v hp hv
    have hv' : ∀ g, (st.restrict (fun h => decide (h < st.top)) t c).viewE? g = st.viewE? g := fun g => by unfold Store.viewE?; rw [retop_node? hwf t c g]
    exact ⟨T, by
      rw [hv', nameCount_congr (st := st) (st' := st.restrict (fun h => decide (h < st.top)) t c) fun w _ => by unfold Store.varTy; rw [hv']]
      exact hT⟩

end Retop

/-- **The knot's invariant at the retopped store** (the tables unchanged, the boundary view with no overlay):
`KOK.sub` at every handle. -/
theorem KOK.retop {P : Env} {E : EnvT} {wk : Wk} {s : RState} (h : KOK P P ⟨E, [], wk⟩ s) {t c : Nat}
    (ht : s.store.top ≤ t) (htc : t ≤ c) (hc : c ≤ 2 ^ 32) :
    KOK P P ⟨E, [], wk⟩ { s with store := s.store.restrict (fun h => decide (h < s.store.top)) t c } := by
  have hwf := h.wf
  have hk := retop_decKept hwf t c (fun _ => true)
  have h0 : KOK P P ⟨E, [], wk⟩ { s with store := s.store.restrict (fun h => decide (h < s.store.top)) t c, hm := s.hm.flush } := by
    refine KOK.sub h hk ?_ (retop_WF hwf ht htc hc)
      (retop_envOK hwf t c h.base) (retop_envOKV hwf t c h.base h.view.wk) (retop_resOK hwf t c h.res) (retop_opened hwf t c h.opened)
      ⟨h.names.entry, h.names.len⟩ h.strict
    exact ⟨fun _ _ _ _ hx => ⟨hx, rfl, rfl, fun _ G h E he => hk.eAt G h E rfl he⟩, fun _ _ _ _ hx => ⟨hx, rfl, rfl, fun _ G h E he => hk.eAt G h E rfl he⟩,
      fun _ _ hx => ⟨hx, rfl, Or.inr rfl⟩, fun _ _ hx => ⟨hx, rfl, rfl⟩,
      fun _ _ _ _ hx => ⟨hx, rfl, rfl, rfl, rfl⟩, fun _ _ hx => ⟨hx, rfl, rfl⟩, fun _ _ hx => ⟨hx, rfl⟩,
      fun _ _ _ hx => ⟨hx, rfl, rfl⟩, fun _ _ _ _ hx => ⟨hx, rfl, fun _ _ => rfl, rfl⟩, fun _ hx => List.eq_of_mem_replicate hx,
      (fun i => by show ({} : Std.HashMap Nat ConLecheX86.Model.AskSlot).get? i = none; simp), (fun _ _ hx => ⟨hx, rfl, rfl⟩),
      (fun i => by show ({} : Std.HashMap Nat ConLecheX86.Model.RkSlot).get? i = none; simp),
      fun _ _ _ _ _ _ hx => ⟨hx, rfl, rfl, fun _ G h E he => hk.eAt G h E rfl he⟩, fun _ _ _ _ hx => ⟨hx, rfl, rfl, fun _ G h E he => hk.eAt G h E rfl he⟩⟩
  exact h0.wordsA s.hm (fun x hx G => (h.maskOK x hx G).imp_right fun ⟨W, hd, hr, hw⟩ => ⟨W, hk.eAt G _ _ rfl hd, hr, hw⟩)
    (fun i a ha => (h.askOK i a ha).of_dec fun G h E he => hk.eAt G h E rfl he)
    fun i a ha => (h.rkOK i a ha).of_dec (fun G h E he => hk.eAt G h E rfl he) fun G h N hN => by
      rw [decodeN_withCtx] at hN ⊢; exact hk.n h N rfl hN

/-- **The working model's invariant at the retopped store** (`KOK` with `LOK` beside it): `KOK.retop`, and
`LOK` by `LOK.of_stale`. The retop leaves `loc` and `lgen` alone, and at the boundary view (no overlay) the
state's own `stamps` and `boundary` say every stored way is older than the current generation, so no way
claims anything about the retopped store. -/
theorem KOKL.retop {P : Env} {E : EnvT} {wk : Wk} {s : RState} (h : KOKL P P ⟨E, [], wk⟩ s) {t c : Nat}
    (ht : s.store.top ≤ t) (htc : t ≤ c) (hc : c ≤ 2 ^ 32) :
    KOKL P P ⟨E, [], wk⟩ { s with store := s.store.restrict (fun h => decide (h < s.store.top)) t c } :=
  have hk := KOK.retop h.toKOK ht htc hc
  { toKOK := hk
    lok := LOK.of_stale hk.view (fun i w hget =>
      ⟨fun l hl => Nat.lt_of_le_of_ne ((h.lok.stamps i w hget).1 l hl) ((h.lok.boundary rfl i w hget).1 l hl),
       fun l hl => Nat.lt_of_le_of_ne ((h.lok.stamps i w hget).2 l hl) ((h.lok.boundary rfl i w hget).2 l hl)⟩)
      (h.lok.pairs_stale rfl) h.lok.at2 (h.lok.pairs2_none rfl) }

/-! ## The working model's boundary invariant at the retopped state -/

/-- A declaration-level state with its store retopped (`retopSt`'s form, at any top `t` and capacity `c`). -/
abbrev retopDS {mkB : EnvV → Bodies} (t c : Nat) (σ : DS (knotCore mkB)) : DS (knotCore mkB) :=
  { σ with core := { σ.core with
      store := σ.core.store.restrict (fun h => decide (h < σ.core.store.top)) t c } }

end ConLecheX86.Link.Kept

namespace ConLecheX86.Link

/-! ## The links of the working model as one value -/

end ConLecheX86.Link
