import ConLecheX86.M3k.CtxSwitch
import ConLecheX86.M4a.ResWalk
import ConLecheX86.M2.ResOK

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.View

section dec
variable {st : Store} (G : List Handle)

theorem mapM_someSome {α β : Type} {f g : α → Option β} (hfg : ∀ x y, f x = some y → ∃ y', g x = some y') :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∃ r', l.mapM g = some r'
  | [], _, _ => ⟨[], by simp⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, -⟩ := h
    obtain ⟨b', hb'⟩ := hfg a b hb
    obtain ⟨bs', hbs'⟩ := mapM_someSome hfg hbs
    exact ⟨b' :: bs', by simp [List.mapM_cons, hb', hbs']⟩

theorem decodeE_someCtx (hst : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) : ∃ e', (st.withCtx G).decodeE h = some e' :=
  decodeE_some (G := st.ctx) hst hd G

theorem decCV_some (hst : st.WF) {cv : CValH} {y : ConstantVal} (h : st.decCV cv = some y) : ∃ y', (st.withCtx G).decCV cv = some y' := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, -⟩ := h
  obtain ⟨c', hc'⟩ := decodeE_someCtx G hst hc
  exact ⟨_, a, by rw [decodeN_withCtx]; exact ha, b, by rw [decNs_withCtx]; exact hb, c', hc', rfl⟩

theorem decFire_some (hst : st.WF) {f : RecRuleFireH} {y : RecRuleFire} (h : st.decFire f = some y) : ∃ y', (st.withCtx G).decFire f = some y' := by
  cases f with
  | plain => exact ⟨.plain, rfl⟩
  | nested lv ps =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, -⟩ := h
    obtain ⟨b', hb'⟩ := mapM_someSome (fun _ _ hx => decodeE_someCtx G hst hx) hb
    exact ⟨_, a, by rw [decLs_withCtx]; exact ha, b', hb', rfl⟩
  | levels lv =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨a, ha, -⟩ := h
    exact ⟨_, a, by rw [decLs_withCtx]; exact ha, rfl⟩

theorem decRule_some (hst : st.WF) {r : RecRuleH} {y : RecRule} (h : st.decRule r = some y) : ∃ y', (st.withCtx G).decRule r = some y' := by
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, -⟩ := h
  obtain ⟨b', hb'⟩ := decFire_some G hst hb
  obtain ⟨c', hc'⟩ := decodeE_someCtx G hst hc
  exact ⟨_, a, by rw [decodeN_withCtx]; exact ha, b', hb', c', hc', rfl⟩

/-- An appended projection table decodes whatever is open. -/
theorem decPT_some (hst : st.WF) {t : ProjTableH} {y : ProjTable} (h : st.decPT t = some y) : ∃ y', (st.withCtx G).decPT t = some y' := by
  simp only [Store.decPT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, d, hd, -⟩ := h
  obtain ⟨d', hd'⟩ := mapM_someSome (fun _ _ hx => decodeE_someCtx G hst hx) hd
  exact ⟨_, a, by rw [decodeN_withCtx]; exact ha, b, by rw [decNs_withCtx]; exact hb, c, by rw [decodeN_withCtx]; exact hc, d', hd', rfl⟩

/-- A constant's record decodes whatever is open. -/
theorem decCI_some (hst : st.WF) {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) : ∃ ci', (st.withCtx G).decCI c = some ci' := by
  cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  · obtain ⟨a, ha, -⟩ := h
    obtain ⟨a', ha'⟩ := decCV_some G hst ha
    exact ⟨_, a', ha', rfl⟩
  · obtain ⟨a, ha, b, hb, -⟩ := h
    obtain ⟨a', ha'⟩ := decCV_some G hst ha
    obtain ⟨b', hb'⟩ := decodeE_someCtx G hst hb
    exact ⟨_, a', ha', b', hb', rfl⟩
  · obtain ⟨a, ha, -⟩ := h
    obtain ⟨a', ha'⟩ := decCV_some G hst ha
    exact ⟨_, a', ha', rfl⟩
  · obtain ⟨a, ha, b, hb, -⟩ := h
    obtain ⟨a', ha'⟩ := decCV_some G hst ha
    exact ⟨_, a', ha', b, decCaps_move hb, rfl⟩
  · obtain ⟨a, ha, b, hb, -⟩ := h
    obtain ⟨a', ha'⟩ := decCV_some G hst ha
    exact ⟨_, a', ha', b, by rw [decodeN_withCtx]; exact hb, rfl⟩
  · obtain ⟨a, ha, b, hb, -⟩ := h
    obtain ⟨a', ha'⟩ := decCV_some G hst ha
    obtain ⟨b', hb'⟩ := mapM_someSome (fun _ _ hx => decRule_some G hst hx) hb
    exact ⟨_, a', ha', b', hb', rfl⟩

end dec

/-! ## The bits -/

section bits
variable {st : Store}

/-- **The R bits are sound whatever is open.** -/
theorem resOK_withCtx {env : Env} (hwf : st.WF) (hR : Store.ResOK env st) (G : List Handle) : Store.ResOK env (st.withCtx G) := by
  intro k hk
  obtain ⟨e, he, hr⟩ := hR k hk
  obtain ⟨e', he'⟩ := decodeE_someCtx G hwf he
  exact ⟨e', he', resT_ren (G := st.ctx) hwf he he' hr⟩

theorem declRes_withCtx {env : Env} (hD : DeclRes st env) (G : List Handle) : DeclRes (st.withCtx G) env := by
  intro n hn
  obtain ⟨N, hN, hs⟩ := hD n hn
  exact ⟨N, by rw [decodeN_withCtx]; exact hN, hs⟩

theorem litRes_withCtx {env : Env} (hL : LitRes st env) (G : List Handle) : LitRes (st.withCtx G) env := ⟨hL.nat, hL.str⟩

/-- **What a step of the store keeps, it keeps under every open context.** -/
theorem grows_withCtx {st' : Store} (hwf : st.WF) (hwf' : st'.WF) (g : Grows st st') (G : List Handle) : Grows (st.withCtx G) (st'.withCtx G) where
  ext := g.ext.withCtx G
  decl := g.decl
  natRes := g.natRes
  strRes := g.strRes
  res := fun env hR hD hL => resOK_withCtx hwf'
    (g.res env (resOK_withCtx (st := st.withCtx G) (wf_withCtx hwf G) hR st.ctx) (declRes_withCtx (st := st.withCtx G) hD st.ctx)
      (litRes_withCtx (st := st.withCtx G) hL st.ctx)) G

/-- The constants walk reads the nodes and the name words. -/
theorem crGo_withCtx (G : List Handle) (V : EnvV) (a : Bool) (b : Bool × Bool) (base : HSet) :
    ∀ (h : Handle) (vis : HSet), crGo (st.withCtx G) V a b base h vis = crGo st V a b base h vis := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro vis
    rw [crGo, crGo]
    rw [show (st.withCtx G).viewE? h = st.viewE? h from rfl]
    split
    · rfl
    · have hf : ∀ n, V.findV (st.withCtx G) n = V.findV st n := fun _ => rfl
      cases st.viewE? h with
      | none => rfl
      | some v =>
        cases v <;> simp only [hf]
        case fvar i ty =>
          split
          · rename_i h1; simp only [ih _ h1]
          · rfl
        case app f x =>
          split
          · rename_i h1
            split
            · rename_i h2; simp only [ih _ h1, ih _ h2]
            · rfl
          · rfl
        case lam ty x =>
          split
          · rename_i h1
            split
            · rename_i h2; simp only [ih _ h1, ih _ h2]
            · rfl
          · rfl
        case forallE ty x =>
          split
          · rename_i h1
            split
            · rename_i h2; simp only [ih _ h1, ih _ h2]
            · rfl
          · rfl
        case letE ty v x =>
          split
          · rename_i h1
            split
            · rename_i h2
              split
              · rename_i h3; simp only [ih _ h1, ih _ h2, ih _ h3]
              · rfl
            · rfl
          · rfl
        case proj sn i e =>
          split
          · split
            · rename_i h1; simp only [ih _ h1]
            · rfl
          · rfl

/-- The marking walk under another open context: the same answer, the same bits. -/
theorem resMarkH_withCtx (G : List Handle) (V : EnvV) (a : Bool) (b : Bool × Bool) (h : Handle) :
    resMarkH (st.withCtx G) V a b h = (resMarkH st V a b h).map fun p => (p.1, p.2.withCtx G) := by
  unfold resMarkH
  split
  · dsimp only
    rw [show ({ st.withCtx G with res := {} } : Store) = ({ st with res := {} } : Store).withCtx G from rfl, crGo_withCtx, Option.map_map]
    rfl
  · unfold constsResolveH
    rw [crGo_withCtx, show crBase (st.withCtx G) V = crBase st V from rfl]
    simp only [Option.map_map]
    rfl

end bits

end ConLecheX86.Prove.View
