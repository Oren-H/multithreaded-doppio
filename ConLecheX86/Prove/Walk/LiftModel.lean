import ConLecheX86.M3a.LiftLink

namespace ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## The memo-free walk on stores -/

mutual

/-- `enter` of the memo-free lift walk: the header cutoff, else the walk. -/
def lwE (amount : Nat) (x : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  if lbrCut st x c then some (x, st) else lw amount x c st
termination_by (x, 1)

/-- The memo-free lift walk on a node past the cutoff: `liftGo` with no memo, on stores. -/
def lw (amount : Nat) (h : Handle) (c : Nat) (st : Store) : Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.bvar i) => if c ≤ i then st.internE (.bvar (i + amount)) else some (h, st)
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, st)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
        match lwE amount f c st with
        | none => none
        | some (f', st) =>
        match lwE amount a c st with
        | none => none
        | some (a', st) => st.internE (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
        match lwE amount ty c st with
        | none => none
        | some (ty', st) =>
        match (if c < satLbr then lwE amount b (c + 1) st else some (b, st)) with
        | none => none
        | some (b', st) => st.internE (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
        match lwE amount ty c st with
        | none => none
        | some (ty', st) =>
        match (if c < satLbr then lwE amount b (c + 1) st else some (b, st)) with
        | none => none
        | some (b', st) => st.internE (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
        match lwE amount ty c st with
        | none => none
        | some (ty', st) =>
        match lwE amount x c st with
        | none => none
        | some (x', st) =>
        match (if c < satLbr then lwE amount b (c + 1) st else some (b, st)) with
        | none => none
        | some (b', st) => st.internE (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
        match lwE amount e c st with
        | none => none
        | some (e', st) => st.internE (.proj sn i e')
    else none
termination_by (h, 0)

end

/-- A memo entry `(h, c) ↦ r` is STABLE at `st`: the memo-free walk from `st` returns `r` and leaves `st` as it is. -/
def Stable (amount : Nat) (st : Store) (h : Handle) (c : Nat) (r : Handle) : Prop :=
  lw amount h c st = some (r, st)

/-- Every entry of a walk state's memo is stable at its store. -/
def MValid (amount : Nat) (s : WS) : Prop :=
  ∀ h c r, s.memo[(h, c)]? = some r → Stable amount s.st h c r

/-! ## Store facts -/

/-- The header of a node is kept by a larger store. -/
theorem hdrD_ext {st st' : Store} (hx : Ext st st') {x : Handle} {v : NodeE} (hv : st.viewE? x = some v) :
    st'.hdrD x = st.hdrD x := by
  unfold Store.viewE? Store.node? at hv
  cases hn : st.nodes[x]? with
  | none => rw [hn] at hv; cases hv
  | some ent =>
    have := hx.nodes x ent hn
    simp only [Store.hdrD, Store.hdr?, this, hn]

theorem lbrCut_ext_view {st st' : Store} (hx : Ext st st') {x : Handle} {v : NodeE} (hv : st.viewE? x = some v)
    (c : Nat) : lbrCut st' x c = lbrCut st x c := by
  have e : st'.lbr x = st.lbr x := by simp only [Store.lbr]; rw [hdrD_ext hx hv]
  simp only [lbrCut, e]

/-- Interning a node that a smaller store already holds at `r`: found, the store unchanged. -/
theorem internE_found {st st2 : Store} {v : NodeE} {r : Handle} (h2 : st2.WF) (hx : Ext st st2)
    (hn : st.node? r = some (.e v)) : st2.internE v = some (r, st2) := by
  have hn2 := hx.node? hn
  have hidx : st2.index[(Node.e v)]? = some r := (h2.index (.e v) r).mpr hn2
  unfold Store.internE Store.intern
  rw [hidx]

/-- A successful intern keeps `WF`, grows the store and leaves the node at the result. -/
theorem internE_ok {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF) (hk : st.KidsOK (.e v))
    (hi : st.internE v = some (r, st')) : st'.WF ∧ Ext st st' ∧ st'.node? r = some (.e v) := by
  obtain ⟨a, b, c, -⟩ := intern_spec hwf hk hi
  exact ⟨a, b, c⟩

theorem viewE_of_nodeE {st : Store} {r : Handle} {v : NodeE} (hn : st.node? r = some (.e v)) :
    st.viewE? r = some v := by
  unfold Store.viewE?; rw [hn]

/-- The children of a node of a well-formed store decode. -/
theorem decodeE_isSome_view {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (st.decodeE h).isSome := decodeE_isSome_of_view hwf hv

theorem isSome_ext {st st' : Store} (hx : Ext st st') {x : Handle} (hs : (st.decodeE x).isSome) :
    (st'.decodeE x).isSome := by
  cases hd : st.decodeE x with
  | none => rw [hd] at hs; cases hs
  | some X => rw [decodeE_ext hx hd]; rfl

theorem opt2_isSome_left {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome) : a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp_all [opt2]

theorem opt3_isSome_all {α β γ δ : Type} {f : α → β → γ → δ} {a : Option α} {b : Option β} {c : Option γ}
    (h : (opt3 f a b c).isSome) : a.isSome ∧ b.isSome ∧ c.isSome := by
  cases a <;> cases b <;> cases c <;> simp_all [opt3]

/-- The children's decodes of a node of a well-formed store, by kind. -/
theorem kids_app {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  exact opt2_isSome_left this

theorem kids_lam {st : Store} (hwf : st.WF) {h t b : Handle} (hv : st.viewE? h = some (.lam t b)) :
    (st.decodeE t).isSome ∧ (st.decodeE b).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  exact opt2_isSome_left this

theorem kids_forallE {st : Store} (hwf : st.WF) {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) :
    (st.decodeE t).isSome ∧ (st.decodeE b).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  exact opt2_isSome_left this

theorem kids_letE {st : Store} (hwf : st.WF) {h t x b : Handle} (hv : st.viewE? h = some (.letE t x b)) :
    (st.decodeE t).isSome ∧ (st.decodeE x).isSome ∧ (st.decodeE b).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  exact opt3_isSome_all this

theorem kids_proj {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) :
    (st.decodeN sn).isSome ∧ (st.decodeE e).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  exact opt2_isSome_left this

theorem isSomeN_ext {st st' : Store} (hx : Ext st st') {x : Handle} (hs : (st.decodeN x).isSome) :
    (st'.decodeN x).isSome := by
  cases hd : st.decodeN x with
  | none => rw [hd] at hs; cases hs
  | some X => rw [decodeN_ext hx hd]; rfl

/-- A decoding handle has an expression view. -/
theorem view_of_isSome {st : Store} {x : Handle} (hs : (st.decodeE x).isSome) : ∃ v, st.viewE? x = some v := by
  cases hv : st.viewE? x with
  | none => rw [decodeE.eq_def, hv] at hs; cases hs
  | some v => exact ⟨v, rfl⟩

/-! ## `lw` keeps `WF`, grows the store, and its result decodes -/

/-- What a run of the walk leaves (`G` of the module text). -/
def GrowsTo (st : Store) (r : Handle) (st1 : Store) : Prop :=
  st1.WF ∧ Ext st st1 ∧ (st1.decodeE r).isSome

theorem GrowsTo.refl {st : Store} (hwf : st.WF) {r : Handle} (hr : (st.decodeE r).isSome) : GrowsTo st r st :=
  ⟨hwf, Ext.refl _, hr⟩

theorem GrowsTo.intern {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF)
    (hi : st.internE v = some (r, st')) (hk : st.KidsOK (.e v)) : GrowsTo st r st' := by
  obtain ⟨h1, h2, h3⟩ := internE_ok hwf hk hi
  exact ⟨h1, h2, decodeE_isSome_view h1 (viewE_of_nodeE h3)⟩

theorem lw_grows (amount : Nat) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → lw amount h c st = some (r, st1) → GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → lwE amount x c st = some (r, st1) → GrowsTo st r st1 := by
    intro x hx c st r st1 hwf hd hrun
    rw [lwE] at hrun
    split at hrun
    · cases hrun; exact GrowsTo.refl hwf hd
    · exact ih x hx c st r st1 hwf hd hrun
  have hbody : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store), st.WF → (st.decodeE x).isSome →
      (if c < satLbr then lwE amount x (c + 1) st else some (x, st)) = some (r, st1) → GrowsTo st r st1 := by
    intro x hx c st r st1 hwf hd hrun
    split at hrun
    · exact henter x hx (c + 1) st r st1 hwf hd hrun
    · cases hrun; exact GrowsTo.refl hwf hd
  intro c st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [lw, hv] at hrun
  cases v with
  | bvar i =>
    simp only at hrun
    split at hrun
    · exact GrowsTo.intern hwf hrun trivial
    · cases hrun; exact GrowsTo.refl hwf hd
  | fvar _ _ => cases hrun; exact GrowsTo.refl hwf hd
  | sort _ => cases hrun; exact GrowsTo.refl hwf hd
  | const _ _ => cases hrun; exact GrowsTo.refl hwf hd
  | natLit _ => cases hrun; exact GrowsTo.refl hwf hd
  | strLit _ => cases hrun; exact GrowsTo.refl hwf hd
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        cases h1 : lwE amount f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter f hf c st f' st₁ hwf kf h1
          cases h2 : lwE amount a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := henter a ha c st₁ a' st₂ w1 (isSome_ext x1 ka) h2
            obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        cases h1 : lwE amount t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
          cases h2 : (if c < satLbr then lwE amount b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := hbody b hb c st₁ b' st₂ w1 (isSome_ext x1 kb) h2
            obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        cases h1 : lwE amount t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
          cases h2 : (if c < satLbr then lwE amount b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := hbody b hb c st₁ b' st₂ w1 (isSome_ext x1 kb) h2
            obtain ⟨w3, x3, d3⟩ := GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          cases h1 : lwE amount t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := henter t ht c st t' st₁ hwf kt h1
            cases h2 : lwE amount x c st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨x', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              obtain ⟨w2, x2, d2⟩ := henter x hx c st₁ x' st₂ w1 (isSome_ext x1 kx) h2
              cases h3 : (if c < satLbr then lwE amount b (c + 1) st₂ else some (b, st₂)) with
              | none => rw [h3] at hrun; cases hrun
              | some p3 =>
                obtain ⟨b', st₃⟩ := p3
                rw [h3] at hrun
                simp only at hrun
                obtain ⟨w3, x3, d3⟩ := hbody b hb c st₂ b' st₃ w2 (isSome_ext (x1.trans x2) kb) h3
                obtain ⟨w4, x4, d4⟩ := GrowsTo.intern w3 hrun
                  ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
                exact ⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only at hrun
    split at hrun
    · rename_i he
      cases h1 : lwE amount e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := henter e he c st e' st₁ hwf ke h1
        obtain ⟨w2, x2, d2⟩ := GrowsTo.intern w1 hrun ⟨isSomeN_ext x1 kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

/-- `lwE` keeps `WF`, grows the store and its result decodes. -/
theorem lwE_grows (amount : Nat) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (hrun : lwE amount x c st = some (r, st1)) : GrowsTo st r st1 := by
  rw [lwE] at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  · exact lw_grows amount x c st r st1 hwf hd hrun

/-- The step into a binder's body keeps `WF`, grows the store and its result decodes. -/
theorem lwB_grows (amount : Nat) {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome)
    (hrun : (if c < satLbr then lwE amount x (c + 1) st else some (x, st)) = some (r, st1)) : GrowsTo st r st1 := by
  split at hrun
  · exact lwE_grows amount hwf hd hrun
  · cases hrun; exact GrowsTo.refl hwf hd

/-- The node an intern leaves at its result (found or added; no `KidsOK` needed). -/
theorem internE_node {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF)
    (hi : st.internE v = some (r, st')) : st'.node? r = some (.e v) := by
  rcases intern_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (hwf.index _ r).mp hidx
  · exact addNode_node_top _ _

/-- An intern only grows the store (no `KidsOK` needed). -/
theorem internE_ext {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF)
    (hi : st.internE v = some (r, st')) : Ext st st' := by
  rcases intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Ext.refl _
  · exact addNode_ext hwf _

/-! ## The rewalk: a run that succeeded succeeds again, unchanged, on every larger store -/

theorem lw_rewalk (amount : Nat) : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → lw amount h c st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → lw amount h c st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → lwE amount x c st = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF → lwE amount x c st2 = some (r, st2) := by
    intro x hx c st r st1 hwf hd hrun st2 hx2 hwf2
    obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [lwE] at hrun ⊢
    split at hrun
    · rename_i hcut
      cases hrun
      rw [lbrCut_ext_view hx2 hv, if_pos hcut]
    · rename_i hcut
      have hg := lw_grows amount x c st r st1 hwf hd hrun
      rw [lbrCut_ext_view (hg.2.1.trans hx2) hv, if_neg hcut]
      exact ih x hx c st r st1 hwf hd hrun st2 hx2 hwf2
  have hbody : ∀ x, x < h → ∀ (c : Nat) (st : Store) (r : Handle) (st1 : Store),
      st.WF → (st.decodeE x).isSome → (if c < satLbr then lwE amount x (c + 1) st else some (x, st)) = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF →
        (if c < satLbr then lwE amount x (c + 1) st2 else some (x, st2)) = some (r, st2) := by
    intro x hx c st r st1 hwf hd hrun st2 hx2 hwf2
    split at hrun
    · rename_i hc; rw [if_pos hc]; exact henter x hx (c + 1) st r st1 hwf hd hrun st2 hx2 hwf2
    · rename_i hc; cases hrun; rw [if_neg hc]
  intro c st r st1 hwf hd hrun st2 hx2 hwf2
  have hg := lw_grows amount h c st r st1 hwf hd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hv2 := hx02.viewE? hv
  rw [lw, hv] at hrun
  rw [lw, hv2]
  cases v with
  | bvar i =>
    simp only at hrun ⊢
    split at hrun
    · rename_i hci
      rw [if_pos hci]
      exact internE_found hwf2 hx2 (internE_node hwf hrun)
    · rename_i hci
      cases hrun
      rw [if_neg hci]
  | fvar _ _ => cases hrun; rfl
  | sort _ => cases hrun; rfl
  | const _ _ => cases hrun; rfl
  | natLit _ => cases hrun; rfl
  | strLit _ => cases hrun; rfl
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        rw [dif_pos hf, dif_pos ha]
        cases h1 : lwE amount f c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := lwE_grows amount hwf kf h1
          cases h2 : lwE amount a c st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := lwE_grows amount g1.1 (isSome_ext g1.2.1 ka) h2
            have x3 := internE_ext g2.1 hrun
            rw [henter f hf c st f' st₁ hwf kf h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [henter a ha c st₁ a' st₂ g1.1 (isSome_ext g1.2.1 ka) h2 st2 (x3.trans hx2) hwf2]
            simp only
            exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        rw [dif_pos ht, dif_pos hb]
        cases h1 : lwE amount t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := lwE_grows amount hwf kt h1
          cases h2 : (if c < satLbr then lwE amount b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := lwB_grows amount g1.1 (isSome_ext g1.2.1 kb) h2
            have x3 := internE_ext g2.1 hrun
            rw [henter t ht c st t' st₁ hwf kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [hbody b hb c st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) h2 st2 (x3.trans hx2) hwf2]
            simp only
            exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        rw [dif_pos ht, dif_pos hb]
        cases h1 : lwE amount t c st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := lwE_grows amount hwf kt h1
          cases h2 : (if c < satLbr then lwE amount b (c + 1) st₁ else some (b, st₁)) with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := lwB_grows amount g1.1 (isSome_ext g1.2.1 kb) h2
            have x3 := internE_ext g2.1 hrun
            rw [henter t ht c st t' st₁ hwf kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [hbody b hb c st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) h2 st2 (x3.trans hx2) hwf2]
            simp only
            exact internE_found hwf2 hx2 (internE_node g2.1 hrun)
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          rw [dif_pos ht, dif_pos hx, dif_pos hb]
          cases h1 : lwE amount t c st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := lwE_grows amount hwf kt h1
            cases h2 : lwE amount x c st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨x', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := lwE_grows amount g1.1 (isSome_ext g1.2.1 kx) h2
              cases h3 : (if c < satLbr then lwE amount b (c + 1) st₂ else some (b, st₂)) with
              | none => rw [h3] at hrun; cases hrun
              | some p3 =>
                obtain ⟨b', st₃⟩ := p3
                rw [h3] at hrun
                simp only at hrun
                have g3 := lwB_grows amount g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
                have x4 := internE_ext g3.1 hrun
                rw [henter t ht c st t' st₁ hwf kt h1 st2
                  (((g2.2.1.trans g3.2.1).trans x4).trans hx2) hwf2]
                simp only
                rw [henter x hx c st₁ x' st₂ g1.1 (isSome_ext g1.2.1 kx) h2 st2
                  ((g3.2.1.trans x4).trans hx2) hwf2]
                simp only
                rw [hbody b hb c st₂ b' st₃ g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) h3 st2
                  (x4.trans hx2) hwf2]
                simp only
                exact internE_found hwf2 hx2 (internE_node g3.1 hrun)
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i he
      rw [dif_pos he]
      cases h1 : lwE amount e c st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := lwE_grows amount hwf ke h1
        have x2 := internE_ext g1.1 hrun
        rw [henter e he c st e' st₁ hwf ke h1 st2 (x2.trans hx2) hwf2]
        simp only
        exact internE_found hwf2 hx2 (internE_node g1.1 hrun)
    · cases hrun

/-- A run's own result is stable at its own store, and at every larger well-formed store. -/
theorem Stable.of_run {amount : Nat} {h : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE h).isSome) (hrun : lw amount h c st = some (r, st1))
    {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) : Stable amount st2 h c r :=
  lw_rewalk amount h c st r st1 hwf hd hrun st2 hx hwf2

/-- A run that succeeded starts at a node. -/
theorem isSome_of_lw {amount : Nat} {h : Handle} {c : Nat} {st : Store} {p : Handle × Store}
    (hwf : st.WF) (hrun : lw amount h c st = some p) : (st.decodeE h).isSome := by
  cases hv : st.viewE? h with
  | none => rw [lw, hv] at hrun; cases hrun
  | some v => exact decodeE_isSome_view hwf hv

/-- A stable entry stays stable as the store grows. -/
theorem Stable.mono {amount : Nat} {st : Store} {h : Handle} {c : Nat} {r : Handle} (hs : Stable amount st h c r)
    (hwf : st.WF) {st2 : Store} (hx : Ext st st2) (hwf2 : st2.WF) : Stable amount st2 h c r :=
  Stable.of_run hwf (isSome_of_lw hwf hs) hs hx hwf2

theorem MValid.mono {amount : Nat} {s : WS} (hm : MValid amount s) (hwf : s.st.WF) {st2 : Store}
    (hx : Ext s.st st2) (hwf2 : st2.WF) : MValid amount { s with st := st2 } :=
  fun h c r he => (hm h c r he).mono hwf hx hwf2

theorem MValid.empty (amount : Nat) (st : Store) : MValid amount { st := st } := by
  intro h c r he; simp at he

/-! ## The policy: `liftGo p` with a stable memo gives `lw`'s handle and store -/

/-- An answer of a walk step on states read as handle and store. -/
abbrev hsOf (o : Option (Handle × WS)) : Option (Handle × Store) := o.map (fun x => (x.1, x.2.st))

/-- The step `o` gives `lw`'s answer `l`, and its memo stays stable. -/
def PolOK (amount : Nat) (o : Option (Handle × WS)) (l : Option (Handle × Store)) : Prop :=
  hsOf o = l ∧ ∀ r s', o = some (r, s') → MValid amount s'

theorem PolOK.none_iff {amount : Nat} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : PolOK amount o l) : o = none → l = none := by
  intro ho; rw [← h.1, ho]; rfl

theorem PolOK.some_eq {amount : Nat} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : PolOK amount o l) {r : Handle} {s' : WS} (ho : o = some (r, s')) : l = some (r, s'.st) ∧ MValid amount s' :=
  ⟨by rw [← h.1, ho]; rfl, h.2 r s' ho⟩

theorem WS.intern_none {s : WS} {v : NodeE} (hi : s.intern v = none) : s.st.internE v = none := by
  unfold WS.intern at hi
  split at hi
  · cases hi
  · assumption

/-- The intern at the end of a descent. -/
theorem pol_intern {amount : Nat} {s : WS} {v : NodeE} (hm : MValid amount s) (hwf : s.st.WF)
    (hfin : ∀ r st', s.st.internE v = some (r, st') → st'.WF) :
    PolOK amount (s.intern v) (s.st.internE v) := by
  cases hi : s.intern v with
  | none => exact ⟨by rw [WS.intern_none hi]; rfl, fun _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨r, s'⟩ := p
    obtain ⟨st', hst, rfl⟩ := WS.intern_eq hi
    refine ⟨by rw [hst]; rfl, fun r' s'' h => ?_⟩
    cases h
    exact hm.mono hwf (internE_ext hwf hst) (hfin r st' hst)

/-- The memo step: a hit is stable, a miss records a stable entry. -/
theorem withMemo_pol {p : MemoPolicy} {amount : Nat} {h : Handle} {c : Nat} {s : WS}
    {body : WS → Option (Handle × WS)} (hwf : s.st.WF) (hd : (s.st.decodeE h).isSome) (hm : MValid amount s)
    (hb : PolOK amount (body s) (lw amount h c s.st)) :
    PolOK amount (withMemo p h c s body) (lw amount h c s.st) := by
  unfold withMemo
  split
  · cases hmem : s.memo[(h, c)]? with
    | some r =>
      simp only
      exact ⟨by rw [hm h c r hmem]; rfl, fun r' s' he => by cases he; exact hm⟩
    | none =>
      simp only
      cases hbody : body s with
      | none => exact ⟨by rw [← hb.1, hbody], fun _ _ he => nomatch he⟩
      | some q =>
        obtain ⟨r, s'⟩ := q
        simp only
        obtain ⟨hl, hm'⟩ := hb.some_eq hbody
        refine ⟨by rw [hl]; rfl, fun r' s'' he => ?_⟩
        cases he
        have hg := lw_grows amount h c s.st r s'.st hwf hd hl
        intro k c' r' hk
        simp only [WS.record, Std.HashMap.getElem?_insert] at hk ⊢
        split at hk
        · rename_i heq
          simp only [beq_iff_eq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          cases hk
          exact Stable.of_run hwf hd hl (Ext.refl _) hg.1
        · exact hm' k c' r' hk
  · exact hb

theorem liftGo_policy (p : MemoPolicy) (amount : Nat) : ∀ (h : Handle) (c : Nat) (s : WS),
    s.st.WF → (s.st.decodeE h).isSome → MValid amount s →
    PolOK amount (liftGo p amount h c s) (lw amount h c s.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (s : WS), s.st.WF → (s.st.decodeE x).isSome → MValid amount s →
      PolOK amount (liftEnter p amount x c s) (lwE amount x c s.st) := by
    intro x hx c s hwf hd hm
    rw [liftEnter, lwE]
    split
    · exact ⟨rfl, fun r s' he => by cases he; exact hm⟩
    · exact ih x hx c s hwf hd hm
  have hbody : ∀ x, x < h → ∀ (c : Nat) (s : WS), s.st.WF → (s.st.decodeE x).isSome → MValid amount s →
      PolOK amount (if c < satLbr then liftEnter p amount x (c + 1) s else some (x, s))
        (if c < satLbr then lwE amount x (c + 1) s.st else some (x, s.st)) := by
    intro x hx c s hwf hd hm
    split
    · exact henter x hx (c + 1) s hwf hd hm
    · exact ⟨rfl, fun r s' he => by cases he; exact hm⟩
  intro c s hwf hd hm
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have leaf : PolOK amount (some (h, s)) (some (h, s.st)) := ⟨rfl, fun r s' he => by cases he; exact hm⟩
  have nn : PolOK amount none none := ⟨rfl, fun _ _ he => nomatch he⟩
  rw [liftGo, hv]
  cases v with
  | bvar i =>
    rw [lw, hv]
    simp only
    by_cases hci : c ≤ i
    · rw [if_pos hci, if_pos hci]
      exact pol_intern hm hwf (fun r st' hi => (GrowsTo.intern hwf hi trivial).1)
    · rw [if_neg hci, if_neg hci]; exact leaf
  | fvar _ _ => rw [lw, hv]; exact leaf
  | sort _ => rw [lw, hv]; exact leaf
  | const _ _ => rw [lw, hv]; exact leaf
  | natLit _ => rw [lw, hv]; exact leaf
  | strLit _ => rw [lw, hv]; exact leaf
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    simp only
    by_cases hf : f < h
    · by_cases ha : a < h
      · rw [dif_pos hf, dif_pos ha]
        refine withMemo_pol hwf hd hm ?_
        rw [lw, hv]; simp only; rw [dif_pos hf, dif_pos ha]
        have e1 := henter f hf c s hwf kf hm
        cases h1 : liftEnter p amount f c s with
        | none => simp only; rw [e1.none_iff h1]; exact nn
        | some q1 =>
          obtain ⟨f', s1⟩ := q1
          obtain ⟨l1, m1⟩ := e1.some_eq h1
          simp only; rw [l1]; simp only
          have g1 := lwE_grows amount hwf kf l1
          have e2 := henter a ha c s1 g1.1 (isSome_ext g1.2.1 ka) m1
          cases h2 : liftEnter p amount a c s1 with
          | none => simp only; rw [e2.none_iff h2]; exact nn
          | some q2 =>
            obtain ⟨a', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2.some_eq h2
            simp only; rw [l2]; simp only
            have g2 := lwE_grows amount g1.1 (isSome_ext g1.2.1 ka) l2
            exact pol_intern m2 g2.1 (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dif_pos hf, dif_neg ha, lw, hv]; simp only; rw [dif_pos hf, dif_neg ha]; exact nn
    · rw [dif_neg hf, lw, hv]; simp only; rw [dif_neg hf]; exact nn
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        refine withMemo_pol hwf hd hm ?_
        rw [lw, hv]; simp only; rw [dif_pos ht, dif_pos hb]
        have e1 := henter t ht c s hwf kt hm
        cases h1 : liftEnter p amount t c s with
        | none => simp only; rw [e1.none_iff h1]; exact nn
        | some q1 =>
          obtain ⟨t', s1⟩ := q1
          obtain ⟨l1, m1⟩ := e1.some_eq h1
          simp only; rw [l1]; simp only
          have g1 := lwE_grows amount hwf kt l1
          have e2 := hbody b hb c s1 g1.1 (isSome_ext g1.2.1 kb) m1
          cases h2 : (if c < satLbr then liftEnter p amount b (c + 1) s1 else some (b, s1)) with
          | none => simp only; rw [e2.none_iff h2]; exact nn
          | some q2 =>
            obtain ⟨b', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2.some_eq h2
            simp only; rw [l2]; simp only
            have g2 := lwB_grows amount g1.1 (isSome_ext g1.2.1 kb) l2
            exact pol_intern m2 g2.1
              (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dif_pos ht, dif_neg hb, lw, hv]; simp only; rw [dif_pos ht, dif_neg hb]; exact nn
    · rw [dif_neg ht, lw, hv]; simp only; rw [dif_neg ht]; exact nn
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        refine withMemo_pol hwf hd hm ?_
        rw [lw, hv]; simp only; rw [dif_pos ht, dif_pos hb]
        have e1 := henter t ht c s hwf kt hm
        cases h1 : liftEnter p amount t c s with
        | none => simp only; rw [e1.none_iff h1]; exact nn
        | some q1 =>
          obtain ⟨t', s1⟩ := q1
          obtain ⟨l1, m1⟩ := e1.some_eq h1
          simp only; rw [l1]; simp only
          have g1 := lwE_grows amount hwf kt l1
          have e2 := hbody b hb c s1 g1.1 (isSome_ext g1.2.1 kb) m1
          cases h2 : (if c < satLbr then liftEnter p amount b (c + 1) s1 else some (b, s1)) with
          | none => simp only; rw [e2.none_iff h2]; exact nn
          | some q2 =>
            obtain ⟨b', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2.some_eq h2
            simp only; rw [l2]; simp only
            have g2 := lwB_grows amount g1.1 (isSome_ext g1.2.1 kb) l2
            exact pol_intern m2 g2.1
              (fun r st' hi => (GrowsTo.intern g2.1 hi ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩).1)
      · rw [dif_pos ht, dif_neg hb, lw, hv]; simp only; rw [dif_pos ht, dif_neg hb]; exact nn
    · rw [dif_neg ht, lw, hv]; simp only; rw [dif_neg ht]; exact nn
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    simp only
    by_cases ht : t < h
    · by_cases hx : x < h
      · by_cases hb : b < h
        · rw [dif_pos ht, dif_pos hx, dif_pos hb]
          refine withMemo_pol hwf hd hm ?_
          rw [lw, hv]; simp only; rw [dif_pos ht, dif_pos hx, dif_pos hb]
          have e1 := henter t ht c s hwf kt hm
          cases h1 : liftEnter p amount t c s with
          | none => simp only; rw [e1.none_iff h1]; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l1, m1⟩ := e1.some_eq h1
            simp only; rw [l1]; simp only
            have g1 := lwE_grows amount hwf kt l1
            have e2 := henter x hx c s1 g1.1 (isSome_ext g1.2.1 kx) m1
            cases h2 : liftEnter p amount x c s1 with
            | none => simp only; rw [e2.none_iff h2]; exact nn
            | some q2 =>
              obtain ⟨x', s2⟩ := q2
              obtain ⟨l2, m2⟩ := e2.some_eq h2
              simp only; rw [l2]; simp only
              have g2 := lwE_grows amount g1.1 (isSome_ext g1.2.1 kx) l2
              have e3 := hbody b hb c s2 g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) m2
              cases h3 : (if c < satLbr then liftEnter p amount b (c + 1) s2 else some (b, s2)) with
              | none => simp only; rw [e3.none_iff h3]; exact nn
              | some q3 =>
                obtain ⟨b', s3⟩ := q3
                obtain ⟨l3, m3⟩ := e3.some_eq h3
                simp only; rw [l3]; simp only
                have g3 := lwB_grows amount g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) l3
                exact pol_intern m3 g3.1 (fun r st' hi => (GrowsTo.intern g3.1 hi
                  ⟨isSome_ext (g2.2.1.trans g3.2.1) g1.2.2, isSome_ext g3.2.1 g2.2.2, g3.2.2⟩).1)
        · rw [dif_pos ht, dif_pos hx, dif_neg hb, lw, hv]; simp only; rw [dif_pos ht, dif_pos hx, dif_neg hb]
          exact nn
      · rw [dif_pos ht, dif_neg hx, lw, hv]; simp only; rw [dif_pos ht, dif_neg hx]; exact nn
    · rw [dif_neg ht, lw, hv]; simp only; rw [dif_neg ht]; exact nn
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    simp only
    by_cases he : e < h
    · rw [dif_pos he]
      refine withMemo_pol hwf hd hm ?_
      rw [lw, hv]; simp only; rw [dif_pos he]
      have e1 := henter e he c s hwf ke hm
      cases h1 : liftEnter p amount e c s with
      | none => simp only; rw [e1.none_iff h1]; exact nn
      | some q1 =>
        obtain ⟨e', s1⟩ := q1
        obtain ⟨l1, m1⟩ := e1.some_eq h1
        simp only; rw [l1]; simp only
        have g1 := lwE_grows amount hwf ke l1
        exact pol_intern m1 g1.1 (fun r st' hi => (GrowsTo.intern g1.1 hi ⟨isSomeN_ext g1.2.1 kn, g1.2.2⟩).1)
    · rw [dif_neg he, lw, hv]; simp only; rw [dif_neg he]; exact nn

/-! ## The top: `liftLBW` does not depend on the memo policy -/

/-- **The walk from an empty memo, read as handle and store, is the memo-free walk**, for every memo
policy, from a well-formed store and a decodable handle. -/
theorem liftGo_top (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    (amount c : Nat) :
    (match liftGo p amount e c { st := st } with
     | some (r, w) => some (r, w.st)
     | none => none) = lw amount e c st := by
  have h := (liftGo_policy p amount e c { st := st } hwf hd (MValid.empty amount st)).1
  rw [← h]; rcases liftGo p amount e c { st := st } with _ | ⟨r, w⟩ <;> rfl

theorem liftLBW_eq_lw (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    (amount c : Nat) :
    liftLBW p st amount e c =
      if amount = 0 then some (e, st)
      else if lbrCut st e c then some (e, st)
      else if c < satLbr then lw amount e c st
      else none := by
  unfold liftLBW
  by_cases h0 : amount = 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  by_cases h1 : lbrCut st e c = true
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : c < satLbr
    · rw [if_pos h2, if_pos h2]; exact liftGo_top p hwf hd amount c
    · rw [if_neg h2, if_neg h2]

/-- The two memo policies give the same lift (the RM wrapper uses `memoAlways`). -/
theorem liftLBW_policy_indep (p q : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle}
    (hd : (st.decodeE e).isSome) (amount c : Nat) :
    liftLBW p st amount e c = liftLBW q st amount e c := by
  rw [liftLBW_eq_lw p hwf hd, liftLBW_eq_lw q hwf hd]

end ConLecheX86.Prove.Walk
