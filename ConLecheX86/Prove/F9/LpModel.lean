import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.M4a.Walks

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.F9.Lp

/-! ## 1. The memo-free answers -/

/-- The answer at a LEVEL handle: `lpGoL` without the visited set. -/
def lpFL (st : Store) (ps : List Handle) (h : Handle) : Option Bool :=
  if !st.hasLP h then some true
  else
    match st.viewL? h with
    | some .zero => some true
    | some (.succ u) => if _hu : u < h then lpFL st ps u else none
    | some (.max u v) =>
      if _hu : u < h then if _hv : v < h then andA (lpFL st ps u) (lpFL st ps v) else none else none
    | some (.imax u v) =>
      if _hu : u < h then if _hv : v < h then andA (lpFL st ps u) (lpFL st ps v) else none else none
    | some (.param n) => some (ps.contains n)
    | none => none
termination_by h

/-- The answer of a list of LEVEL handles, left to right over `lpFL`: `lpGoLL` without the visited set. -/
def lpFLL (st : Store) (ps : List Handle) : List Handle → Option Bool
  | [] => some true
  | u :: us => andA (lpFL st ps u) (lpFLL st ps us)

/-- The answer at a LEVEL-LIST handle: `lpGoLs` without the visited set. -/
def lpFLs (st : Store) (ps : List Handle) (h : Handle) : Option Bool :=
  if !st.hasLP h then some true
  else
    match st.viewLs? h with
    | some us => lpFLL st ps us
    | none => none

/-- The answer at an EXPRESSION handle: `lpGoE` without the visited set. -/
def lpFE (st : Store) (ps : List Handle) (h : Handle) : Option Bool :=
  if !st.hasLP h then some true
  else
    match st.viewE? h with
    | some (.bvar _) => some true
    | some (.fvar _ ty) => if _hty : ty < h then lpFE st ps ty else none
    | some (.sort u) => lpFL st ps u
    | some (.const _ us) => lpFLs st ps us
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then andA (lpFE st ps f) (lpFE st ps a) else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then andA (lpFE st ps ty) (lpFE st ps b) else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then andA (lpFE st ps ty) (lpFE st ps b) else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        andA (lpFE st ps ty) (andA (lpFE st ps v) (lpFE st ps b))
      else none else none else none
    | some (.natLit _) => some true
    | some (.strLit _) => some true
    | some (.proj _ _ e) => if _he : e < h then lpFE st ps e else none
    | none => none
termination_by h

/-- The answer at a handle, by the node's kind (what the machine's one function computes). -/
def lpAns (st : Store) (ps : List Handle) (h : Handle) : Option Bool :=
  match st.node? h with
  | some (.e _) => lpFE st ps h | some (.l _) => lpFL st ps h | some (.ls _) => lpFLs st ps h | _ => none

/-- A visited set is SOUND when every handle in it answers `true`. -/
def Sound (st : Store) (ps : List Handle) (vis : HSet) : Prop :=
  ∀ x, vis.contains x = true → lpAns st ps x = some true

/-- The children the walk visits at a node, in the walk's order (`param`'s name and `const`'s name are not
visited; a level list's elements are). -/
def kidsW : Node → List Handle
  | .e (.fvar _ ty) => [ty]
  | .e (.sort u) => [u]
  | .e (.const _ us) => [us]
  | .e (.app f a) => [f, a]
  | .e (.lam t b) => [t, b]
  | .e (.forallE t b) => [t, b]
  | .e (.letE t v b) => [t, v, b]
  | .e (.proj _ _ e) => [e]
  | .l (.succ u) => [u]
  | .l (.max u v) => [u, v]
  | .l (.imax u v) => [u, v]
  | .ls us => us
  | _ => []

variable {st : Store} {ps : List Handle}

/-! ## 2. Views and decodes -/

theorem node_of_viewE {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : st.node? h = some (.e v) := by
  cases hn : st.node? h with
  | none => simp [Store.viewE?, hn] at hv
  | some w => cases w <;> simp_all [Store.viewE?]

theorem node_of_viewL {h : Handle} {v : NodeL} (hv : st.viewL? h = some v) : st.node? h = some (.l v) := by
  cases hn : st.node? h with
  | none => simp [Store.viewL?, hn] at hv
  | some w => cases w <;> simp_all [Store.viewL?]

theorem node_of_viewLs {h : Handle} {us : List Handle} (hv : st.viewLs? h = some us) :
    st.node? h = some (.ls us) := by
  cases hn : st.node? h with
  | none => simp [Store.viewLs?, hn] at hv
  | some w => cases w <;> simp_all [Store.viewLs?]

theorem viewE_of_node {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) : st.viewE? h = some v := by
  simp [Store.viewE?, hv]

theorem viewL_of_node {h : Handle} {v : NodeL} (hv : st.node? h = some (.l v)) : st.viewL? h = some v := by
  simp [Store.viewL?, hv]

theorem viewLs_of_node {h : Handle} {us : List Handle} (hv : st.node? h = some (.ls us)) :
    st.viewLs? h = some us := by
  simp [Store.viewLs?, hv]

theorem decodes_of_node (hwf : st.WF) {h : Handle} {w : Node} (hv : st.node? h = some w) : st.Decodes h w := by
  unfold Store.node? at hv
  cases he : st.nodes[h]? with
  | none => simp [he] at hv
  | some ent =>
    simp only [he, Option.map_some, Option.some.injEq] at hv
    subst hv
    exact hwf.decodes h ent he

theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {x : Option α} {y : Option β}
    (hd : (opt2 f x y).isSome = true) : x.isSome = true ∧ y.isSome = true := by
  cases x <;> cases y <;> simp_all [opt2]

theorem viewE_of_decodeE {x : Handle} (hd : (st.decodeE x).isSome = true) : ∃ v, st.viewE? x = some v := by
  rw [Store.decodeE] at hd
  cases hv : st.viewE? x with
  | none => simp [hv] at hd
  | some v => exact ⟨v, rfl⟩

theorem viewL_of_decodeL {x : Handle} (hd : (st.decodeL x).isSome = true) : ∃ v, st.viewL? x = some v := by
  rw [Store.decodeL] at hd
  cases hv : st.viewL? x with
  | none => simp [hv] at hd
  | some v => exact ⟨v, rfl⟩

theorem decodeLList_isSome : ∀ {us : List Handle}, (st.decodeLList us).isSome = true →
    ∀ u ∈ us, (st.decodeL u).isSome = true
  | [], _, u, hu => by simp at hu
  | v :: vs, hd, u, hu => by
    simp only [Store.decodeLList] at hd
    obtain ⟨h1, h2⟩ := opt2_isSome hd
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h1
    · exact decodeLList_isSome h2 u hu

theorem viewLs_of_decodeLs {x : Nat} (hd : (st.decodeLs x).isSome = true) :
    ∃ us, st.viewLs? x = some us ∧ ∀ u : Nat, u ∈ us → u < x ∧ ∃ l, st.viewL? u = some l := by
  unfold Store.decodeLs at hd
  cases hv : st.viewLs? x with
  | none => simp [hv] at hd
  | some us =>
    simp only [hv] at hd
    refine ⟨us, rfl, ?_⟩
    split at hd
    · rename_i hall
      intro u hu
      exact ⟨by simpa using List.all_eq_true.1 hall u hu, viewL_of_decodeL (decodeLList_isSome hd u hu)⟩
    · simp at hd

/-! ## 3. Children (one lemma per shape; every `<` at `Nat`) -/

theorem kidE_fvar (hwf : st.WF) {h ty : Nat} {i : Nat} (hv : st.node? h = some (.e (.fvar i ty))) :
    ty < h ∧ ∃ x, st.viewE? ty = some x := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases hty : ty < h
  · simp only [hty, dite_true, Option.isSome_map] at hd
    exact ⟨hty, viewE_of_decodeE hd⟩
  · simp [hty] at hd

theorem kidE_sort (hwf : st.WF) {h u : Nat} (hv : st.node? h = some (.e (.sort u))) :
    u < h ∧ ∃ x, st.viewL? u = some x := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases hu : u < h
  · simp only [below, hu, ite_true, Option.isSome_map] at hd
    exact ⟨hu, viewL_of_decodeL hd⟩
  · simp [below, hu] at hd

theorem kidE_const (hwf : st.WF) {h n us : Nat} (hv : st.node? h = some (.e (.const n us))) :
    us < h ∧ ∃ x, st.viewLs? us = some x := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  obtain ⟨_, h2⟩ := opt2_isSome hd
  by_cases hu : us < h
  · simp only [below, hu, ite_true] at h2
    obtain ⟨x, hx, _⟩ := viewLs_of_decodeLs h2
    exact ⟨hu, x, hx⟩
  · simp [below, hu] at h2

theorem kidE_app (hwf : st.WF) {h f a : Nat} (hv : st.node? h = some (.e (.app f a))) :
    f < h ∧ a < h ∧ (∃ x, st.viewE? f = some x) ∧ (∃ y, st.viewE? a = some y) := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases hf : f < h
  · by_cases ha : a < h
    · simp only [hf, ha, dite_true] at hd
      obtain ⟨h1, h2⟩ := opt2_isSome hd
      exact ⟨hf, ha, viewE_of_decodeE h1, viewE_of_decodeE h2⟩
    · simp [hf, ha] at hd
  · simp [hf] at hd

theorem kidE_lam (hwf : st.WF) {h t b : Nat} (hv : st.node? h = some (.e (.lam t b))) :
    t < h ∧ b < h ∧ (∃ x, st.viewE? t = some x) ∧ (∃ y, st.viewE? b = some y) := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases ht : t < h
  · by_cases hb : b < h
    · simp only [ht, hb, dite_true] at hd
      obtain ⟨h1, h2⟩ := opt2_isSome hd
      exact ⟨ht, hb, viewE_of_decodeE h1, viewE_of_decodeE h2⟩
    · simp [ht, hb] at hd
  · simp [ht] at hd

theorem kidE_forallE (hwf : st.WF) {h t b : Nat} (hv : st.node? h = some (.e (.forallE t b))) :
    t < h ∧ b < h ∧ (∃ x, st.viewE? t = some x) ∧ (∃ y, st.viewE? b = some y) := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases ht : t < h
  · by_cases hb : b < h
    · simp only [ht, hb, dite_true] at hd
      obtain ⟨h1, h2⟩ := opt2_isSome hd
      exact ⟨ht, hb, viewE_of_decodeE h1, viewE_of_decodeE h2⟩
    · simp [ht, hb] at hd
  · simp [ht] at hd

theorem opt3_isSome {α β γ δ : Type} {f : α → β → γ → δ} {x : Option α} {y : Option β} {z : Option γ}
    (hd : (opt3 f x y z).isSome = true) : x.isSome = true ∧ y.isSome = true ∧ z.isSome = true := by
  cases x <;> cases y <;> cases z <;> simp_all [opt3]

theorem kidE_letE (hwf : st.WF) {h t v b : Nat} (hv : st.node? h = some (.e (.letE t v b))) :
    t < h ∧ v < h ∧ b < h ∧ (∃ x, st.viewE? t = some x) ∧ (∃ y, st.viewE? v = some y) ∧
      (∃ z, st.viewE? b = some z) := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases ht : t < h
  · by_cases hv' : v < h
    · by_cases hb : b < h
      · simp only [ht, hv', hb, dite_true] at hd
        obtain ⟨h1, h2, h3⟩ := opt3_isSome hd
        exact ⟨ht, hv', hb, viewE_of_decodeE h1, viewE_of_decodeE h2, viewE_of_decodeE h3⟩
      · simp [ht, hv', hb] at hd
    · simp [ht, hv'] at hd
  · simp [ht] at hd

theorem kidE_proj (hwf : st.WF) {h sn e : Nat} {i : Nat} (hv : st.node? h = some (.e (.proj sn i e))) :
    e < h ∧ ∃ x, st.viewE? e = some x := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases he : e < h
  · simp only [he, dite_true] at hd
    obtain ⟨_, h2⟩ := opt2_isSome hd
    exact ⟨he, viewE_of_decodeE h2⟩
  · simp [he] at hd

theorem kidL_succ (hwf : st.WF) {h u : Nat} (hv : st.node? h = some (.l (.succ u))) :
    u < h ∧ ∃ x, st.viewL? u = some x := by
  have hd : (st.decodeL h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeL, viewL_of_node hv] at hd
  by_cases hu : u < h
  · simp only [hu, dite_true, Option.isSome_map] at hd
    exact ⟨hu, viewL_of_decodeL hd⟩
  · simp [hu] at hd

theorem kidL_max (hwf : st.WF) {h u v : Nat} (hv : st.node? h = some (.l (.max u v))) :
    u < h ∧ v < h ∧ (∃ x, st.viewL? u = some x) ∧ (∃ y, st.viewL? v = some y) := by
  have hd : (st.decodeL h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeL, viewL_of_node hv] at hd
  by_cases hu : u < h
  · by_cases hv' : v < h
    · simp only [hu, hv', dite_true] at hd
      obtain ⟨h1, h2⟩ := opt2_isSome hd
      exact ⟨hu, hv', viewL_of_decodeL h1, viewL_of_decodeL h2⟩
    · simp [hu, hv'] at hd
  · simp [hu] at hd

theorem kidL_imax (hwf : st.WF) {h u v : Nat} (hv : st.node? h = some (.l (.imax u v))) :
    u < h ∧ v < h ∧ (∃ x, st.viewL? u = some x) ∧ (∃ y, st.viewL? v = some y) := by
  have hd : (st.decodeL h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeL, viewL_of_node hv] at hd
  by_cases hu : u < h
  · by_cases hv' : v < h
    · simp only [hu, hv', dite_true] at hd
      obtain ⟨h1, h2⟩ := opt2_isSome hd
      exact ⟨hu, hv', viewL_of_decodeL h1, viewL_of_decodeL h2⟩
    · simp [hu, hv'] at hd
  · simp [hu] at hd

theorem kidLs (hwf : st.WF) {h : Nat} {us : List Nat} (hv : st.node? h = some (.ls us)) :
    ∀ u : Nat, u ∈ us → u < h ∧ ∃ x, st.viewL? u = some x := by
  have hd : (st.decodeLs h).isSome = true := decodes_of_node hwf hv
  obtain ⟨us', hus', hall⟩ := viewLs_of_decodeLs hd
  rw [viewLs_of_node hv, Option.some.injEq] at hus'
  subst hus'
  exact hall

/-- A node of one of the three kinds. -/
theorem kind_of_viewE {c : Handle} (hc : ∃ x, st.viewE? c = some x) : ∃ w, st.node? c = some w ∧ LpKind w := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨.e x, node_of_viewE hx, trivial⟩

theorem kind_of_viewL {c : Handle} (hc : ∃ x, st.viewL? c = some x) : ∃ w, st.node? c = some w ∧ LpKind w := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨.l x, node_of_viewL hx, trivial⟩

theorem kind_of_viewLs {c : Handle} (hc : ∃ x, st.viewLs? c = some x) :
    ∃ w, st.node? c = some w ∧ LpKind w := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨.ls x, node_of_viewLs hx, trivial⟩

/-- **Every child the walk visits is below its parent and is a node of one of the three kinds.** -/
theorem kids_kind_lt (hwf : st.WF) {h : Nat} {v : Node} (hv : st.node? h = some v) :
    ∀ c : Nat, c ∈ kidsW v → c < h ∧ ∃ w, st.node? c = some w ∧ LpKind w := by
  intro c hc
  match v, hv with
  | .e (.bvar _), _ | .e (.natLit _), _ | .e (.strLit _), _ | .l .zero, _ | .l (.param _), _
  | .n _, _ | .s _, _ => simp [kidsW] at hc
  | .e (.fvar _ ty), hv =>
    simp only [kidsW, List.mem_singleton] at hc; subst hc
    obtain ⟨h1, h2⟩ := kidE_fvar hwf hv; exact ⟨h1, kind_of_viewE h2⟩
  | .e (.sort u), hv =>
    simp only [kidsW, List.mem_singleton] at hc; subst hc
    obtain ⟨h1, h2⟩ := kidE_sort hwf hv; exact ⟨h1, kind_of_viewL h2⟩
  | .e (.const _ us), hv =>
    simp only [kidsW, List.mem_singleton] at hc; subst hc
    obtain ⟨h1, h2⟩ := kidE_const hwf hv; exact ⟨h1, kind_of_viewLs h2⟩
  | .e (.proj _ _ e), hv =>
    simp only [kidsW, List.mem_singleton] at hc; subst hc
    obtain ⟨h1, h2⟩ := kidE_proj hwf hv; exact ⟨h1, kind_of_viewE h2⟩
  | .e (.app f a), hv =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_app hwf hv
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1, kind_of_viewE h3⟩
    · exact ⟨h2, kind_of_viewE h4⟩
  | .e (.lam t b), hv =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_lam hwf hv
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1, kind_of_viewE h3⟩
    · exact ⟨h2, kind_of_viewE h4⟩
  | .e (.forallE t b), hv =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_forallE hwf hv
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1, kind_of_viewE h3⟩
    · exact ⟨h2, kind_of_viewE h4⟩
  | .e (.letE t x b), hv =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kidE_letE hwf hv
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨h1, kind_of_viewE h4⟩
    · exact ⟨h2, kind_of_viewE h5⟩
    · exact ⟨h3, kind_of_viewE h6⟩
  | .l (.succ u), hv =>
    simp only [kidsW, List.mem_singleton] at hc; subst hc
    obtain ⟨h1, h2⟩ := kidL_succ hwf hv; exact ⟨h1, kind_of_viewL h2⟩
  | .l (.max u x), hv =>
    obtain ⟨h1, h2, h3, h4⟩ := kidL_max hwf hv
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1, kind_of_viewL h3⟩
    · exact ⟨h2, kind_of_viewL h4⟩
  | .l (.imax u x), hv =>
    obtain ⟨h1, h2, h3, h4⟩ := kidL_imax hwf hv
    simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1, kind_of_viewL h3⟩
    · exact ⟨h2, kind_of_viewL h4⟩
  | .ls us, hv =>
    simp only [kidsW] at hc
    obtain ⟨h1, h2⟩ := kidLs hwf hv c hc
    exact ⟨h1, kind_of_viewL h2⟩

/-- **Children, the kind**: every child the walk visits is a node of one of the three kinds. -/
theorem kids_kind (hwf : st.WF) {h : Nat} {v : Node} (hv : st.node? h = some v) :
    ∀ c : Nat, c ∈ kidsW v → ∃ w, st.node? c = some w ∧ LpKind w :=
  fun c hc => (kids_kind_lt hwf hv c hc).2

/-- **The elements of a level list** (the machine's loop): each is below the list's handle and a live node. -/
theorem ls_kids (hwf : st.WF) {h : Nat} {us : List Nat} (hv : st.node? h = some (.ls us)) :
    ∀ i (hi : i < us.length), us[i] < h ∧ (st.node? us[i]).isSome = true := by
  intro i hi
  obtain ⟨h1, x, hx⟩ := kidLs hwf hv us[i] (List.getElem_mem hi)
  exact ⟨h1, by simp [node_of_viewL hx]⟩

/-- The elements of a level list are LEVEL nodes. -/
theorem ls_kids_l (hwf : st.WF) {h : Nat} {us : List Nat} (hv : st.node? h = some (.ls us)) :
    ∀ i (hi : i < us.length), ∃ l, st.node? us[i] = some (.l l) := by
  intro i hi
  obtain ⟨_, x, hx⟩ := kidLs hwf hv us[i] (List.getElem_mem hi)
  exact ⟨x, node_of_viewL hx⟩

/-! ## 4. The raw unfoldings (view and `<` hypotheses only) -/

section raw
variable {h : Nat}

theorem lpFL_cut (hlp : st.hasLP h = false) : lpFL st ps h = some true := by
  rw [lpFL]; simp [hlp]

theorem lpFL_zero (hv : st.viewL? h = some .zero) (hlp : st.hasLP h = true) : lpFL st ps h = some true := by
  rw [lpFL]; simp [hlp, hv]

theorem lpFL_succ {u : Nat} (hv : st.viewL? h = some (.succ u)) (hlp : st.hasLP h = true) (hu : u < h) :
    lpFL st ps h = lpFL st ps u := by
  rw [lpFL]; simp [hlp, hv, hu]

theorem lpFL_max {u v : Nat} (hv : st.viewL? h = some (.max u v)) (hlp : st.hasLP h = true) (hu : u < h)
    (hv' : v < h) : lpFL st ps h = andA (lpFL st ps u) (lpFL st ps v) := by
  rw [lpFL]; simp [hlp, hv, hu, hv']

theorem lpFL_imax {u v : Nat} (hv : st.viewL? h = some (.imax u v)) (hlp : st.hasLP h = true) (hu : u < h)
    (hv' : v < h) : lpFL st ps h = andA (lpFL st ps u) (lpFL st ps v) := by
  rw [lpFL]; simp [hlp, hv, hu, hv']

theorem lpFL_param {n : Nat} (hv : st.viewL? h = some (.param n)) (hlp : st.hasLP h = true) :
    lpFL st ps h = some (ps.contains n) := by
  rw [lpFL]; simp [hlp, hv]

theorem lpFLs_cut (hlp : st.hasLP h = false) : lpFLs st ps h = some true := by
  unfold lpFLs; simp [hlp]

theorem lpFLs_ls {us : List Handle} (hv : st.viewLs? h = some us) (hlp : st.hasLP h = true) :
    lpFLs st ps h = lpFLL st ps us := by
  unfold lpFLs; simp [hlp, hv]

theorem lpFE_cut (hlp : st.hasLP h = false) : lpFE st ps h = some true := by
  rw [lpFE]; simp [hlp]

theorem lpFE_bvar {i : Nat} (hv : st.viewE? h = some (.bvar i)) (hlp : st.hasLP h = true) :
    lpFE st ps h = some true := by
  rw [lpFE]; simp [hlp, hv]

theorem lpFE_natLit {n : Nat} (hv : st.viewE? h = some (.natLit n)) (hlp : st.hasLP h = true) :
    lpFE st ps h = some true := by
  rw [lpFE]; simp [hlp, hv]

theorem lpFE_strLit {x : Nat} (hv : st.viewE? h = some (.strLit x)) (hlp : st.hasLP h = true) :
    lpFE st ps h = some true := by
  rw [lpFE]; simp [hlp, hv]

theorem lpFE_fvar {i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) (hlp : st.hasLP h = true)
    (hty : ty < h) : lpFE st ps h = lpFE st ps ty := by
  rw [lpFE]; simp [hlp, hv, hty]

theorem lpFE_sort {u : Nat} (hv : st.viewE? h = some (.sort u)) (hlp : st.hasLP h = true) :
    lpFE st ps h = lpFL st ps u := by
  rw [lpFE]; simp [hlp, hv]

theorem lpFE_const {n us : Nat} (hv : st.viewE? h = some (.const n us)) (hlp : st.hasLP h = true) :
    lpFE st ps h = lpFLs st ps us := by
  rw [lpFE]; simp [hlp, hv]

theorem lpFE_app {f a : Nat} (hv : st.viewE? h = some (.app f a)) (hlp : st.hasLP h = true) (hf : f < h)
    (ha : a < h) : lpFE st ps h = andA (lpFE st ps f) (lpFE st ps a) := by
  rw [lpFE]; simp [hlp, hv, hf, ha]

theorem lpFE_lam {t b : Nat} (hv : st.viewE? h = some (.lam t b)) (hlp : st.hasLP h = true) (ht : t < h)
    (hb : b < h) : lpFE st ps h = andA (lpFE st ps t) (lpFE st ps b) := by
  rw [lpFE]; simp [hlp, hv, ht, hb]

theorem lpFE_forallE {t b : Nat} (hv : st.viewE? h = some (.forallE t b)) (hlp : st.hasLP h = true)
    (ht : t < h) (hb : b < h) : lpFE st ps h = andA (lpFE st ps t) (lpFE st ps b) := by
  rw [lpFE]; simp [hlp, hv, ht, hb]

theorem lpFE_letE {t v b : Nat} (hv : st.viewE? h = some (.letE t v b)) (hlp : st.hasLP h = true)
    (ht : t < h) (hv' : v < h) (hb : b < h) :
    lpFE st ps h = andA (lpFE st ps t) (andA (lpFE st ps v) (lpFE st ps b)) := by
  rw [lpFE]; simp [hlp, hv, ht, hv', hb]

theorem lpFE_proj {sn i e : Nat} (hv : st.viewE? h = some (.proj sn i e)) (hlp : st.hasLP h = true)
    (he : e < h) : lpFE st ps h = lpFE st ps e := by
  rw [lpFE]; simp [hlp, hv, he]

end raw

/-! ## 5. `lpAns` by kind, the cutoff -/

theorem lpAns_of_viewE {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : lpAns st ps h = lpFE st ps h := by
  unfold lpAns; rw [node_of_viewE hv]

theorem lpAns_of_viewL {h : Handle} {v : NodeL} (hv : st.viewL? h = some v) : lpAns st ps h = lpFL st ps h := by
  unfold lpAns; rw [node_of_viewL hv]

theorem lpAns_of_viewLs {h : Handle} {us : List Handle} (hv : st.viewLs? h = some us) :
    lpAns st ps h = lpFLs st ps h := by
  unfold lpAns; rw [node_of_viewLs hv]

/-- **Cutoff** at an expression node. -/
theorem lpAns_cut_e {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) (hlp : st.hasLP h = false) :
    lpAns st ps h = some true := by
  rw [lpAns_of_viewE (viewE_of_node hv), lpFE_cut hlp]

/-- **Cutoff** at a level node. -/
theorem lpAns_cut_l {h : Handle} {v : NodeL} (hv : st.node? h = some (.l v)) (hlp : st.hasLP h = false) :
    lpAns st ps h = some true := by
  rw [lpAns_of_viewL (viewL_of_node hv), lpFL_cut hlp]

/-- **Cutoff** at a level-list node. -/
theorem lpAns_cut_ls {h : Handle} {us : List Handle} (hv : st.node? h = some (.ls us))
    (hlp : st.hasLP h = false) : lpAns st ps h = some true := by
  rw [lpAns_of_viewLs (viewLs_of_node hv), lpFLs_cut hlp]

/-- **Cutoff** at a node of any of the three kinds. -/
theorem lpAns_cut {h : Handle} {v : Node} (hv : st.node? h = some v) (hk : LpKind v)
    (hlp : st.hasLP h = false) : lpAns st ps h = some true := by
  cases v with
  | e x => exact lpAns_cut_e hv hlp
  | l x => exact lpAns_cut_l hv hlp
  | ls us => exact lpAns_cut_ls hv hlp
  | n _ => simp [LpKind] at hk
  | s _ => simp [LpKind] at hk
  | bs _ => simp [LpKind] at hk

/-! ## 6. Lists -/

/-- All elements answer `true`: the list answers `true` (any answer function). -/
theorem allA_true {ans : Handle → Option Bool} :
    ∀ {us : List Handle}, (∀ i (hi : i < us.length), ans us[i] = some true) → allA ans us = some true
  | [], _ => rfl
  | u :: us, h => by
    have h0 : ans u = some true := h 0 (by simp)
    have ht : allA ans us = some true :=
      allA_true fun i hi => h (i + 1) (by simp; omega)
    simp only [allA, h0, ht]
    rfl

/-- The elements before `j` answer `true` and the `j`-th `false`: the list answers `false`. -/
theorem allA_false {ans : Handle → Option Bool} :
    ∀ {us : List Handle} {j : Nat} (hj : j < us.length), (∀ i (hi : i < j), ans us[i] = some true) →
      ans us[j] = some false → allA ans us = some false
  | [], j, hj, _, _ => by simp at hj
  | u :: us, 0, _, _, hf => by
    have h0 : ans u = some false := by simpa using hf
    simp only [allA, h0]
    rfl
  | u :: us, j + 1, hj, hpre, hf => by
    have h0 : ans u = some true := by simpa using hpre 0 (by omega)
    have hj' : j < us.length := by simp at hj; omega
    have ht : allA ans us = some false :=
      allA_false hj' (fun i hi => by simpa using hpre (i + 1) (by omega)) (by simpa using hf)
    simp only [allA, h0, ht]
    rfl

theorem lpFLL_eq_allA : ∀ {us : List Handle}, (∀ u ∈ us, ∃ l, st.viewL? u = some l) →
    lpFLL st ps us = allA (lpAns st ps) us
  | [], _ => rfl
  | u :: us, hall => by
    obtain ⟨l, hl⟩ := hall u (by simp)
    simp only [lpFLL, allA, lpAns_of_viewL hl]
    rw [lpFLL_eq_allA (fun x hx => hall x (by simp [hx]))]

/-! ## 7. The one-level equations -/

theorem lpFE_step (hwf : st.WF) {h : Nat} {v : NodeE} (hv : st.node? h = some (.e v))
    (hlp : st.hasLP h = true) : lpFE st ps h = stepA ps (lpAns st ps) (.e v) := by
  have hve := viewE_of_node hv
  cases v with
  | bvar i => rw [lpFE_bvar hve hlp]; rfl
  | natLit n => rw [lpFE_natLit hve hlp]; rfl
  | strLit x => rw [lpFE_strLit hve hlp]; rfl
  | fvar i ty =>
    obtain ⟨h1, ⟨_, h2⟩⟩ := kidE_fvar hwf hv
    rw [lpFE_fvar hve hlp h1]; simp only [stepA, lpAns_of_viewE h2]
  | sort u =>
    obtain ⟨_, ⟨_, h2⟩⟩ := kidE_sort hwf hv
    rw [lpFE_sort hve hlp]; simp only [stepA, lpAns_of_viewL h2]
  | const n us =>
    obtain ⟨_, ⟨_, h2⟩⟩ := kidE_const hwf hv
    rw [lpFE_const hve hlp]; simp only [stepA, lpAns_of_viewLs h2]
  | proj sn i e =>
    obtain ⟨h1, ⟨_, h2⟩⟩ := kidE_proj hwf hv
    rw [lpFE_proj hve hlp h1]; simp only [stepA, lpAns_of_viewE h2]
  | app f a =>
    obtain ⟨h1, h2, ⟨_, h3⟩, ⟨_, h4⟩⟩ := kidE_app hwf hv
    rw [lpFE_app hve hlp h1 h2]; simp only [stepA, lpAns_of_viewE h3, lpAns_of_viewE h4]
  | lam t b =>
    obtain ⟨h1, h2, ⟨_, h3⟩, ⟨_, h4⟩⟩ := kidE_lam hwf hv
    rw [lpFE_lam hve hlp h1 h2]; simp only [stepA, lpAns_of_viewE h3, lpAns_of_viewE h4]
  | forallE t b =>
    obtain ⟨h1, h2, ⟨_, h3⟩, ⟨_, h4⟩⟩ := kidE_forallE hwf hv
    rw [lpFE_forallE hve hlp h1 h2]; simp only [stepA, lpAns_of_viewE h3, lpAns_of_viewE h4]
  | letE t x b =>
    obtain ⟨h1, h2, h3, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩⟩ := kidE_letE hwf hv
    rw [lpFE_letE hve hlp h1 h2 h3]
    simp only [stepA, lpAns_of_viewE h4, lpAns_of_viewE h5, lpAns_of_viewE h6]

theorem lpFL_step (hwf : st.WF) {h : Nat} {v : NodeL} (hv : st.node? h = some (.l v))
    (hlp : st.hasLP h = true) : lpFL st ps h = stepA ps (lpAns st ps) (.l v) := by
  have hvl := viewL_of_node hv
  cases v with
  | zero => rw [lpFL_zero hvl hlp]; rfl
  | param n => rw [lpFL_param hvl hlp]; rfl
  | succ u =>
    obtain ⟨h1, ⟨_, h2⟩⟩ := kidL_succ hwf hv
    rw [lpFL_succ hvl hlp h1]; simp only [stepA, lpAns_of_viewL h2]
  | max u x =>
    obtain ⟨h1, h2, ⟨_, h3⟩, ⟨_, h4⟩⟩ := kidL_max hwf hv
    rw [lpFL_max hvl hlp h1 h2]; simp only [stepA, lpAns_of_viewL h3, lpAns_of_viewL h4]
  | imax u x =>
    obtain ⟨h1, h2, ⟨_, h3⟩, ⟨_, h4⟩⟩ := kidL_imax hwf hv
    rw [lpFL_imax hvl hlp h1 h2]; simp only [stepA, lpAns_of_viewL h3, lpAns_of_viewL h4]

theorem lpFLs_step (hwf : st.WF) {h : Nat} {us : List Nat} (hv : st.node? h = some (.ls us))
    (hlp : st.hasLP h = true) : lpFLs st ps h = stepA ps (lpAns st ps) (.ls us) := by
  rw [lpFLs_ls (viewLs_of_node hv) hlp, lpFLL_eq_allA (fun u hu => (kidLs hwf hv u hu).2)]
  rfl

/-- **The one-level equations of the walk hold for `lpAns`** : at every live node of the three
kinds, the cutoff (`hasLP` clear: `true`) or one level of the walk over the children's answers. -/
theorem lpAns_spec (hwf : st.WF) : LpSpec st ps (lpAns st ps) := by
  intro h v hv hk
  cases hlp : st.hasLP h with
  | false =>
    rw [lpAns_cut hv hk hlp]
    rfl
  | true =>
    simp only [ite_true]
    cases v with
    | e x => rw [lpAns_of_viewE (viewE_of_node hv)]; exact lpFE_step hwf hv hlp
    | l x => rw [lpAns_of_viewL (viewL_of_node hv)]; exact lpFL_step hwf hv hlp
    | ls us => rw [lpAns_of_viewLs (viewLs_of_node hv)]; exact lpFLs_step hwf hv hlp
    | n _ => simp [LpKind] at hk
    | s _ => simp [LpKind] at hk
    | bs _ => simp [LpKind] at hk

/-! ## 8. The memo lemmas: the model's walk with a sound visited set gives the memo-free answer -/

theorem Sound.empty : Sound st ps {} := by
  intro x hx
  simp at hx

theorem Sound.insert {vis : HSet} {x : Handle} (hs : Sound st ps vis) (hx : lpAns st ps x = some true) :
    Sound st ps (vis.insert x) := by
  intro y hy
  simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact hs y hy

/-- A part of an all-walk that agrees, then the rest (the model's `seqW`, the answer's `andA`). -/
theorem chain {r : Option (Bool × HSet)} {a c : Option Bool} {k : HSet → Option (Bool × HSet)}
    {P : HSet → Prop} (h1 : ∃ b v, r = some (b, v) ∧ a = some b ∧ P v)
    (h2 : a = some true → ∀ v, P v → ∃ b v', k v = some (b, v') ∧ c = some b ∧ P v') :
    ∃ b v, seqW r k = some (b, v) ∧ andA a c = some b ∧ P v := by
  obtain ⟨b, v, rfl, rfl, hp⟩ := h1
  cases b
  · exact ⟨false, v, rfl, rfl, hp⟩
  · exact h2 rfl v hp

/-- The last part of an all-walk, then the mark of the node. -/
theorem chain_last {r : Option (Bool × HSet)} {a : Option Bool} {h : Handle} {P : HSet → Prop}
    (h1 : ∃ b v, r = some (b, v) ∧ a = some b ∧ P v) (h2 : a = some true → ∀ v, P v → P (v.insert h)) :
    ∃ b v, seqW r (fun v => some (true, v.insert h)) = some (b, v) ∧ a = some b ∧ P v := by
  obtain ⟨b, v, rfl, rfl, hp⟩ := h1
  cases b
  · exact ⟨false, v, rfl, rfl, hp⟩
  · exact ⟨true, v.insert h, rfl, rfl, h2 rfl v hp⟩

theorem lpGoL_memo_aux (hwf : st.WF) : ∀ (h : Nat) (vis : HSet), (∃ l, st.viewL? h = some l) →
    Sound st ps vis → ∃ b vis', lpGoL st ps h vis = some (b, vis') ∧ lpFL st ps h = some b ∧ Sound st ps vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis ⟨l, hl⟩ hs
  by_cases hlp : st.hasLP h = false
  · refine ⟨true, vis, ?_, lpFL_cut hlp, hs⟩
    rw [lpGoL]; simp [hlp]
  have hlp' : st.hasLP h = true := by simpa using hlp
  by_cases hc : vis.contains h = true
  · refine ⟨true, vis, ?_, ?_, hs⟩
    · rw [lpGoL]; simp [hlp', hc]
    · rw [← lpAns_of_viewL hl]; exact hs h hc
  rw [lpGoL]
  simp only [hlp', hc, Bool.not_true, Bool.false_eq_true, ite_false, hl]
  have hnode := node_of_viewL hl
  cases l with
  | zero => exact ⟨true, vis, rfl, lpFL_zero hl hlp', hs⟩
  | param n =>
    by_cases hp : ps.contains n = true
    · simp only [hp, ite_true]
      have hF : lpFL st ps h = some true := by rw [lpFL_param hl hlp', hp]
      exact ⟨true, vis.insert h, rfl, hF, hs.insert (by rw [lpAns_of_viewL hl, hF])⟩
    · simp only [hp, Bool.false_eq_true, ite_false]
      exact ⟨false, vis, rfl, by rw [lpFL_param hl hlp']; simpa using hp, hs⟩
  | succ u =>
    obtain ⟨h1, h2⟩ := kidL_succ hwf hnode
    have heq := lpFL_succ (ps := ps) hl hlp' h1
    simp only [h1, dite_true]
    rw [heq]
    exact chain_last (ih u h1 vis h2 hs) fun ht v hv => hv.insert (by rw [lpAns_of_viewL hl, heq, ht])
  | max u x =>
    obtain ⟨h1, h2, h3, h4⟩ := kidL_max hwf hnode
    have heq := lpFL_max (ps := ps) hl hlp' h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih u h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih x h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [lpAns_of_viewL hl, heq, ht1, ht2]; rfl)
  | imax u x =>
    obtain ⟨h1, h2, h3, h4⟩ := kidL_imax hwf hnode
    have heq := lpFL_imax (ps := ps) hl hlp' h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih u h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih x h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [lpAns_of_viewL hl, heq, ht1, ht2]; rfl)

/-- **THE MEMO LEMMA, levels**: `lpGoL` with a sound visited set answers `lpFL`, and leaves a sound set. -/
theorem lpGoL_memo (hwf : st.WF) {h : Handle} {vis : HSet} (hv : ∃ l, st.viewL? h = some l)
    (hs : Sound st ps vis) :
    ∃ b vis', lpGoL st ps h vis = some (b, vis') ∧ lpFL st ps h = some b ∧ Sound st ps vis' :=
  lpGoL_memo_aux hwf h vis hv hs

theorem lpGoLL_memo_aux (hwf : st.WF) : ∀ (us : List Handle) (vis : HSet),
    (∀ u ∈ us, ∃ l, st.viewL? u = some l) → Sound st ps vis →
    ∃ b vis', lpGoLL st ps us vis = some (b, vis') ∧ lpFLL st ps us = some b ∧ Sound st ps vis'
  | [], vis, _, hs => ⟨true, vis, rfl, rfl, hs⟩
  | u :: us, vis, hall, hs => by
    simp only [lpGoLL, lpFLL]
    exact chain (lpGoL_memo hwf (hall u (by simp)) hs) fun _ v hs1 =>
      lpGoLL_memo_aux hwf us v (fun x hx => hall x (by simp [hx])) hs1

/-- **THE MEMO LEMMA, level lists**: `lpGoLs` with a sound visited set answers `lpFLs`. -/
theorem lpGoLs_memo (hwf : st.WF) {h : Handle} {vis : HSet} (hv : ∃ us, st.viewLs? h = some us)
    (hs : Sound st ps vis) :
    ∃ b vis', lpGoLs st ps h vis = some (b, vis') ∧ lpFLs st ps h = some b ∧ Sound st ps vis' := by
  obtain ⟨us, hl⟩ := hv
  by_cases hlp : st.hasLP h = false
  · refine ⟨true, vis, ?_, lpFLs_cut hlp, hs⟩
    unfold lpGoLs; simp [hlp]
  have hlp' : st.hasLP h = true := by simpa using hlp
  by_cases hc : vis.contains h = true
  · refine ⟨true, vis, ?_, ?_, hs⟩
    · unfold lpGoLs; simp [hlp', hc]
    · rw [← lpAns_of_viewLs hl]; exact hs h hc
  have heq := lpFLs_ls (ps := ps) hl hlp'
  unfold lpGoLs
  simp only [hlp', hc, Bool.not_true, Bool.false_eq_true, ite_false, hl]
  rw [heq]
  exact chain_last (lpGoLL_memo_aux hwf us vis (fun u hu => (kidLs hwf (node_of_viewLs hl) u hu).2) hs)
    fun ht v hv => hv.insert (by rw [lpAns_of_viewLs hl, heq, ht])

theorem lpGoE_memo_aux (hwf : st.WF) : ∀ (h : Nat) (vis : HSet), (∃ e, st.viewE? h = some e) →
    Sound st ps vis → ∃ b vis', lpGoE st ps h vis = some (b, vis') ∧ lpFE st ps h = some b ∧ Sound st ps vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis ⟨l, hl⟩ hs
  by_cases hlp : st.hasLP h = false
  · refine ⟨true, vis, ?_, lpFE_cut hlp, hs⟩
    rw [lpGoE]; simp [hlp]
  have hlp' : st.hasLP h = true := by simpa using hlp
  by_cases hc : vis.contains h = true
  · refine ⟨true, vis, ?_, ?_, hs⟩
    · rw [lpGoE]; simp [hlp', hc]
    · rw [← lpAns_of_viewE hl]; exact hs h hc
  rw [lpGoE]
  simp only [hlp', hc, Bool.not_true, Bool.false_eq_true, ite_false, hl]
  have hnode := node_of_viewE hl
  cases l with
  | bvar i => exact ⟨true, vis, rfl, lpFE_bvar hl hlp', hs⟩
  | natLit n => exact ⟨true, vis, rfl, lpFE_natLit hl hlp', hs⟩
  | strLit x => exact ⟨true, vis, rfl, lpFE_strLit hl hlp', hs⟩
  | fvar i ty =>
    obtain ⟨h1, h2⟩ := kidE_fvar hwf hnode
    have heq := lpFE_fvar (ps := ps) hl hlp' h1
    simp only [h1, dite_true]
    rw [heq]
    exact chain_last (ih ty h1 vis h2 hs) fun ht v hv => hv.insert (by rw [lpAns_of_viewE hl, heq, ht])
  | proj sn i e =>
    obtain ⟨h1, h2⟩ := kidE_proj hwf hnode
    have heq := lpFE_proj (ps := ps) hl hlp' h1
    simp only [h1, dite_true]
    rw [heq]
    exact chain_last (ih e h1 vis h2 hs) fun ht v hv => hv.insert (by rw [lpAns_of_viewE hl, heq, ht])
  | sort u =>
    obtain ⟨_, h2⟩ := kidE_sort hwf hnode
    have heq := lpFE_sort (ps := ps) hl hlp'
    rw [heq]
    exact chain_last (lpGoL_memo hwf h2 hs) fun ht v hv => hv.insert (by rw [lpAns_of_viewE hl, heq, ht])
  | const n us =>
    obtain ⟨_, h2⟩ := kidE_const hwf hnode
    have heq := lpFE_const (ps := ps) hl hlp'
    rw [heq]
    exact chain_last (lpGoLs_memo hwf h2 hs) fun ht v hv => hv.insert (by rw [lpAns_of_viewE hl, heq, ht])
  | app f a =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_app hwf hnode
    have heq := lpFE_app (ps := ps) hl hlp' h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih f h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih a h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [lpAns_of_viewE hl, heq, ht1, ht2]; rfl)
  | lam t b =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_lam hwf hnode
    have heq := lpFE_lam (ps := ps) hl hlp' h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih b h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [lpAns_of_viewE hl, heq, ht1, ht2]; rfl)
  | forallE t b =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_forallE hwf hnode
    have heq := lpFE_forallE (ps := ps) hl hlp' h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih b h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [lpAns_of_viewE hl, heq, ht1, ht2]; rfl)
  | letE t x b =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kidE_letE hwf hnode
    have heq := lpFE_letE (ps := ps) hl hlp' h1 h2 h3
    simp only [h1, h2, h3, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h4 hs) fun ht1 v1 hs1 =>
      chain (ih x h2 v1 h5 hs1) fun ht2 v2 hs2 =>
        chain_last (ih b h3 v2 h6 hs2) fun ht3 v3 hs3 =>
          hs3.insert (by rw [lpAns_of_viewE hl, heq, ht1, ht2, ht3]; rfl)

/-- **THE MEMO LEMMA, expressions**: `lpGoE` with a sound visited set answers `lpFE`, and leaves a sound set. -/
theorem lpGoE_memo (hwf : st.WF) {h : Handle} {vis : HSet} (hv : ∃ e, st.viewE? h = some e)
    (hs : Sound st ps vis) :
    ∃ b vis', lpGoE st ps h vis = some (b, vis') ∧ lpFE st ps h = some b ∧ Sound st ps vis' :=
  lpGoE_memo_aux hwf h vis hv hs

/-- **The model's `allLPDefinedH` is the memo-free answer** at every expression handle. -/
theorem allLPDefinedH_eq (hwf : st.WF) {h : Handle} (hv : ∃ e, st.viewE? h = some e) :
    allLPDefinedH st ps h = lpAns st ps h := by
  obtain ⟨e, he⟩ := hv
  rw [lpAns_of_viewE he]
  unfold allLPDefinedH
  by_cases hlp : st.hasLP h = false
  · simp [hlp, lpFE_cut hlp]
  · have hlp' : st.hasLP h = true := by simpa using hlp
    obtain ⟨b, vis', hr, hF, _⟩ := lpGoE_memo (ps := ps) hwf ⟨e, he⟩ (Sound.empty (st := st))
    simp [hlp', hr, hF]

/-! ## 9. Totality -/

end ConLecheX86.Prove.F9.Lp
