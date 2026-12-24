module

public import ConLecheX86.M1.LinkBase

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## Helpers: a view gives the node, a node gives the header (under `WF`) -/

/-- Under `WF`, the header read at a handle that holds node `v` is `hdrOf st v`. -/
theorem hdrD_of_node {st : Store} (hwf : st.WF) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : st.hdrD h = hdrOf st v := by
  simp only [Store.node?, Option.map_eq_some_iff] at hv
  obtain ⟨ent, he, rfl⟩ := hv
  simp only [Store.hdrD, Store.hdr?, he, Option.map_some, Option.getD_some]
  exact hwf.hdr h ent he

theorem hdrD_of_viewE {st : Store} (hwf : st.WF) {h : Handle} {x : NodeE}
    (hv : st.viewE? h = some x) : st.hdrD h = hdrOf st (.e x) :=
  hdrD_of_node hwf (node?_of_viewE hv)

theorem hdrD_of_viewL {st : Store} (hwf : st.WF) {h : Handle} {x : NodeL}
    (hv : st.viewL? h = some x) : st.hdrD h = hdrOf st (.l x) :=
  hdrD_of_node hwf (node?_of_viewL hv)

theorem hdrD_of_viewLs {st : Store} (hwf : st.WF) {h : Handle} {hs : List Handle}
    (hv : st.viewLs? h = some hs) : st.hdrD h = hdrOf st (.ls hs) :=
  hdrD_of_node hwf (node?_of_viewLs hv)

/-- A list decode has the length of the handle list. -/
theorem decodeLList_length {st : Store} :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us → hs.length = us.length
  | [], us, hd => by
    simp only [Store.decodeLList, Option.some.injEq] at hd
    subst hd
    rfl
  | u :: hs, us, hd => by
    simp only [Store.decodeLList] at hd
    cases h1 : st.decodeL u with
    | none => simp only [h1, opt2, reduceCtorEq] at hd
    | some l =>
      cases h2 : st.decodeLList hs with
      | none => simp only [h1, h2, opt2, reduceCtorEq] at hd
      | some ls =>
        simp only [h1, h2, opt2, Option.some.injEq] at hd
        subst hd
        simp only [List.length_cons, decodeLList_length h2]

/-! ## The derived header: facts of the decode -/

/-- Loose-bvar range: at most the saturation value, and exact below it (con-leche's `bvarBRaw_exact`
form; `Expr.bvarB_eq` turns `bvarBound` into con-leche's `bvarB`). -/
theorem lbr_spec {st : Store} (hwf : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    st.lbr h ≤ satLbr ∧ (st.lbr h < satLbr → st.lbr h = e.bvarBound) := by
  induction e generalizing h with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrSucc, Expr.bvarBound]
    omega
  | fvar idx ety _ =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, Nat.zero_le,
      implies_true, and_self]
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, Nat.zero_le,
      implies_true, and_self]
  | const n us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, Nat.zero_le,
      implies_true, and_self]
  | app ef ea ihf iha =>
    obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
    have h1 := ihf hf
    have h2 := iha ha
    simp only [Store.lbr] at h1 h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound]
    omega
  | lam et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Store.lbr] at h1 h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, lbrPred]
    split <;> omega
  | forallE et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Store.lbr] at h1 h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, lbrPred]
    split <;> omega
  | letE et ev eb iht ihv ihb =>
    obtain ⟨t, v, b, hv, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
    have h1 := iht ht
    have h2 := ihv hv'
    have h3 := ihb hb
    simp only [Store.lbr] at h1 h2 h3
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, lbrPred]
    split <;> omega
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, Nat.zero_le,
        implies_true, and_self]
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, Nat.zero_le,
        implies_true, and_self]
    | byteArrayVal b =>
      obtain ⟨w, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound, Nat.zero_le,
        implies_true, and_self]
  | proj n i ee ih =>
    obtain ⟨nh, eh, hv, -, -, -, he⟩ := decodeE_proj_inv hd
    have h1 := ih he
    simp only [Store.lbr] at h1
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, Expr.bvarBound]
    exact h1

/-- **Every variable of a stored term has an index of at most `satLbr`** (`Node.fits`: below `2 ^ 16`), so the
loose-bvar bound of a stored term is at most `satLbr + 1`. -/
theorem decodeE_bvarBound_le {st : Store} (hwf : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    e.bvarBound ≤ satLbr + 1 := by
  induction e generalizing h with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    have hn := node?_of_viewE hv
    simp only [Store.node?, Option.map_eq_some_iff] at hn
    obtain ⟨ent, he, hq⟩ := hn
    have hf := hwf.fits h ent he
    rw [hq] at hf
    simp only [Node.fits, decide_eq_true_eq] at hf
    simp only [Expr.bvarBound, satLbr]
    omega
  | fvar idx ety _ => simp only [Expr.bvarBound, Nat.zero_le]
  | sort u => simp only [Expr.bvarBound, Nat.zero_le]
  | const n us => simp only [Expr.bvarBound, Nat.zero_le]
  | app ef ea ihf iha =>
    obtain ⟨f, a, -, -, -, hf, ha⟩ := decodeE_app_inv hd
    have h1 := ihf hf
    have h2 := iha ha
    simp only [Expr.bvarBound]
    omega
  | lam et eb iht ihb =>
    obtain ⟨t, b, -, -, -, ht, hb⟩ := decodeE_lam_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Expr.bvarBound]
    omega
  | forallE et eb iht ihb =>
    obtain ⟨t, b, -, -, -, ht, hb⟩ := decodeE_forallE_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Expr.bvarBound]
    omega
  | letE et ev eb iht ihv ihb =>
    obtain ⟨t, v, b, -, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
    have h1 := iht ht
    have h2 := ihv hv'
    have h3 := ihb hb
    simp only [Expr.bvarBound]
    omega
  | lit l => simp only [Expr.bvarBound, Nat.zero_le]
  | proj n i ee ih =>
    obtain ⟨nh, eh, -, -, -, -, he⟩ := decodeE_proj_inv hd
    have h1 := ih he
    simp only [Expr.bvarBound]
    exact h1

theorem hasFV_spec {st : Store} (hwf : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    st.hasFV h = e.hasFvar := by
  induction e generalizing h with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar]
  | fvar idx ety _ =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar]
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar]
  | const n us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar]
  | app ef ea ihf iha =>
    obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
    have h1 := ihf hf
    have h2 := iha ha
    simp only [Store.hasFV] at h1 h2
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar, h1, h2]
  | lam et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Store.hasFV] at h1 h2
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar, h1, h2]
  | forallE et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Store.hasFV] at h1 h2
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar, h1, h2]
  | letE et ev eb iht ihv ihb =>
    obtain ⟨t, v, b, hv, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
    have h1 := iht ht
    have h2 := ihv hv'
    have h3 := ihb hb
    simp only [Store.hasFV] at h1 h2 h3
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar, h1, h2, h3]
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar]
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar]
    | byteArrayVal b =>
      obtain ⟨w, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar]
  | proj n i ee ih =>
    obtain ⟨nh, eh, hv, -, -, -, he⟩ := decodeE_proj_inv hd
    have h1 := ih he
    simp only [Store.hasFV] at h1
    simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf, Expr.hasFvar, h1]

/-- The level form of `hasLP_specL`, proved first (the expression form uses it). -/
theorem hasLP_level {st : Store} (hwf : st.WF) {h : Handle} {u : Level}
    (hd : st.decodeL h = some u) : st.hasLP h = u.hasParam := by
  induction u generalizing h with
  | zero =>
    have hv := decodeL_inv hd
    simp only at hv
    simp only [Store.hasLP, hdrD_of_viewL hwf hv, hdrOf, Level.hasParam]
  | succ u' ih =>
    have h0 := decodeL_inv hd
    simp only at h0
    obtain ⟨a, hv, -, ha⟩ := h0
    have h1 := ih ha
    simp only [Store.hasLP] at h1
    simp only [Store.hasLP, hdrD_of_viewL hwf hv, hdrOf, Level.hasParam, h1]
  | max u₁ u₂ ih₁ ih₂ =>
    have h0 := decodeL_inv hd
    simp only at h0
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := h0
    have h1 := ih₁ ha
    have h2 := ih₂ hb
    simp only [Store.hasLP] at h1 h2
    simp only [Store.hasLP, hdrD_of_viewL hwf hv, hdrOf, Level.hasParam, h1, h2]
  | imax u₁ u₂ ih₁ ih₂ =>
    have h0 := decodeL_inv hd
    simp only at h0
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := h0
    have h1 := ih₁ ha
    have h2 := ih₂ hb
    simp only [Store.hasLP] at h1 h2
    simp only [Store.hasLP, hdrD_of_viewL hwf hv, hdrOf, Level.hasParam, h1, h2]
  | param n =>
    have h0 := decodeL_inv hd
    simp only at h0
    obtain ⟨nh, hv, -, -⟩ := h0
    simp only [Store.hasLP, hdrD_of_viewL hwf hv, hdrOf, Level.hasParam]

/-- The headers of a decoded list of level handles: `any` of the `lp` bits is `any hasParam`. -/
theorem hasLP_levelList {st : Store} (hwf : st.WF) :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us →
      hs.any (fun u => (st.hdrD u).lp) = us.any Level.hasParam
  | [], us, hd => by
    simp only [Store.decodeLList, Option.some.injEq] at hd
    subst hd
    rfl
  | u :: hs, us, hd => by
    simp only [Store.decodeLList] at hd
    cases h1 : st.decodeL u with
    | none => simp only [h1, opt2, reduceCtorEq] at hd
    | some l =>
      cases h2 : st.decodeLList hs with
      | none => simp only [h1, h2, opt2, reduceCtorEq] at hd
      | some ls =>
        simp only [h1, h2, opt2, Option.some.injEq] at hd
        subst hd
        have e1 := hasLP_level hwf h1
        simp only [Store.hasLP] at e1
        simp only [List.any_cons, e1, hasLP_levelList hwf h2]

/-- The level-list form of `hasLP_specLs`, proved first (the expression form uses it). -/
theorem hasLP_levels {st : Store} (hwf : st.WF) {h : Handle} {us : List Level}
    (hd : st.decodeLs h = some us) : st.hasLP h = us.any Level.hasParam := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  simp only [Store.hasLP, hdrD_of_viewLs hwf hv, hdrOf]
  exact hasLP_levelList hwf hl

theorem hasLP_spec {st : Store} (hwf : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    st.hasLP h = e.hasLevelParam := by
  induction e generalizing h with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam]
  | fvar idx ety ih =>
    obtain ⟨_, ty, -, hv, -, ht⟩ := decodeE_fvar_inv hd
    have h1 := ih ht
    simp only [Store.hasLP] at h1
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1]
  | sort u =>
    obtain ⟨uh, hv, -, hu⟩ := decodeE_sort_inv hd
    have h1 := hasLP_level hwf hu
    simp only [Store.hasLP] at h1
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1]
  | const n us =>
    obtain ⟨nh, ush, hv, -, -, -, hus⟩ := decodeE_const_inv hd
    have h1 := hasLP_levels hwf hus
    simp only [Store.hasLP] at h1
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1]
  | app ef ea ihf iha =>
    obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
    have h1 := ihf hf
    have h2 := iha ha
    simp only [Store.hasLP] at h1 h2
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1, h2]
  | lam et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Store.hasLP] at h1 h2
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1, h2]
  | forallE et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
    have h1 := iht ht
    have h2 := ihb hb
    simp only [Store.hasLP] at h1 h2
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1, h2]
  | letE et ev eb iht ihv ihb =>
    obtain ⟨t, v, b, hv, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
    have h1 := iht ht
    have h2 := ihv hv'
    have h3 := ihb hb
    simp only [Store.hasLP] at h1 h2 h3
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1, h2, h3]
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam]
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam]
    | byteArrayVal b =>
      obtain ⟨w, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam]
  | proj n i ee ih =>
    obtain ⟨nh, eh, hv, -, -, -, he⟩ := decodeE_proj_inv hd
    have h1 := ih he
    simp only [Store.hasLP] at h1
    simp only [Store.hasLP, hdrD_of_viewE hwf hv, hdrOf, Expr.hasLevelParam, h1]

theorem hasLP_specL {st : Store} (hwf : st.WF) {h : Handle} {u : Level}
    (hd : st.decodeL h = some u) : st.hasLP h = u.hasParam :=
  hasLP_level hwf hd

theorem hasLP_specLs {st : Store} (hwf : st.WF) {h : Handle} {us : List Level}
    (hd : st.decodeLs h = some us) : st.hasLP h = us.any Level.hasParam :=
  hasLP_levels hwf hd

theorem lsLen_spec {st : Store} {h : Handle} {us : List Level} (hd : st.decodeLs h = some us) :
    st.lsLen? h = some us.length := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  simp only [Store.lsLen?, hv, Option.map_some, decodeLList_length hl]

end ConLecheX86.Link
