-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3k.CtxSwitch
public import ConLecheX86.M3a.OpenH
public import ConLecheX86.M3a.IotaLinkBase

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

variable {P env : Env} {fe : EnvV}

/-! ## Places -/

theorem padTo_length (l : List Handle) (d : Nat) : (padTo l d).length = d := by
  simp only [padTo, List.length_append, List.length_take, List.length_replicate]; omega

theorem padTo_get (l : List Handle) {d p : Nat} (hp : p < d) : (padTo l d)[p]?.getD 0 = l[p]?.getD 0 := by
  unfold padTo
  by_cases h : p < l.length
  · rw [List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take_of_lt hp]
  · rw [List.getElem?_append_right (by simp only [List.length_take]; omega), List.getElem?_eq_none (by omega : l.length ≤ p)]
    rw [List.getElem?_replicate]
    split <;> rfl

/-- An entry of the padded list that is not empty is an entry of the list. -/
theorem padTo_entry {l : List Handle} {d p : Nat} {v : Handle} (h : (padTo l d)[p]? = some v) (h0 : v ≠ 0) : p < d ∧ l[p]? = some v := by
  have hp : p < d := by
    have := (List.getElem?_eq_some_iff.mp h).1
    rwa [padTo_length] at this
  refine ⟨hp, ?_⟩
  have h1 := padTo_get l hp
  rw [h, Option.getD_some] at h1
  cases hl : l[p]? with
  | none => rw [hl] at h1; exact absurd h1 h0
  | some w => rw [hl, Option.getD_some] at h1; rw [h1]

theorem snoc_get_lt {l : List Handle} {v : Handle} {d p : Nat} (hl : l.length = d) (hp : p < d) : (l ++ [v])[p]? = l[p]? :=
  List.getElem?_append_left (by omega)

theorem snoc_get_last {l : List Handle} {v : Handle} {d : Nat} (hl : l.length = d) : (l ++ [v])[d]? = some v := by
  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl

theorem snoc_get_some {l : List Handle} {v w : Handle} {d p : Nat} (hl : l.length = d) (h : (l ++ [v])[p]? = some w) : (p < d ∧ l[p]? = some w) ∨ (p = d ∧ w = v) := by
  have hp : p < d + 1 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa [hl] using this
  by_cases h1 : p < d
  · exact Or.inl ⟨h1, by rwa [snoc_get_lt hl h1] at h⟩
  · obtain rfl : p = d := by omega
    rw [snoc_get_last hl] at h
    exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩

/-- The new variable's place, when no place below holds it. -/
theorem idxOf_snoc {l : List Handle} {v d : Nat} (hl : l.length = d) (hn : ∀ p : Nat, l[p]? ≠ some v) : (l ++ [v]).idxOf? v = some d := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simp [hl], ?_, ?_⟩
  · rw [List.getElem_append_right (by omega)]; simp
  · intro j hj he
    have hj' : j < l.length := by omega
    rw [List.getElem_append_left hj'] at he
    exact hn j (by rw [List.getElem?_eq_getElem hj', he])

theorem numIn_snoc {l : List Handle} {v i d : Nat} (hl : l.length = d) (hi : 2 ^ 29 ≤ i) (hn : ∀ p : Nat, l[p]? ≠ some v) : numIn (l ++ [v]) v i = d := by
  simp only [numIn, Nat.not_lt.mpr hi, if_false, idxOf_snoc hl hn]

/-- An older entry keeps its place when the list is cut and filled above it. -/
theorem idxOf_padTo {l : List Handle} {v w d p : Nat} (h : l.idxOf? w = some p) (hp : p < d) (h0 : w ≠ 0) : (padTo l d ++ [v]).idxOf? w = some p := by
  rw [List.idxOf?_eq_some_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have hlen := padTo_length l d
  have get : ∀ {j : Nat} (hj : j < d) (hj' : j < (padTo l d ++ [v]).length), (padTo l d ++ [v])[j] = l[j]?.getD 0 := by
    intro j hj hj'
    have h4 := padTo_get l hj
    rw [← snoc_get_lt (v := v) hlen hj, List.getElem?_eq_getElem hj', Option.getD_some] at h4
    exact h4
  refine ⟨by rw [List.length_append, hlen]; exact Nat.lt_succ_of_lt hp, ?_, fun j hj he => ?_⟩
  · rw [get hp, List.getElem?_eq_getElem h1, h2]; rfl
  · rw [get (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some] at he
    exact h3 j hj he

/-! ## The names -/

theorem nameCount_le {st : Store} {l : List Handle} {d : Nat} {T : Handle} : nameCount st l d T ≤ d :=
  Nat.le_trans List.countP_le_length (by simp only [List.length_take]; omega)

/-- Cutting and filling a list above `d` does not change the count below. -/
theorem nameCount_padTo {st : Store} (hwf : st.WF) {l : List Handle} {d p : Nat} {T : Handle} (hp : p ≤ d) (w : List Handle) :
    nameCount st (padTo l d ++ w) p T = nameCount st l p T := by
  unfold nameCount padTo
  rw [List.take_append_of_le_length (by simp only [List.length_append, List.length_take, List.length_replicate]; omega), List.take_append,
    List.take_take, Nat.min_eq_left hp, List.countP_append]
  have : ((List.replicate (d - l.length) (0 : Handle)).take (p - (l.take d).length)).countP (fun v => decide (st.varTy v = some T)) = 0 := by
    rw [List.countP_eq_zero]
    intro v hv
    have := List.eq_of_mem_replicate (List.mem_of_mem_take hv)
    subst this
    rw [varTy_zero hwf]; simp
  rw [this, Nat.add_zero]

/-- A place below `d` with a variable of the type `T` is counted. -/
theorem nameCount_lt {st : Store} {l : List Handle} {d p : Nat} {T v : Handle} (hp : p < d) (hv : l[p]? = some v) (hT : st.varTy v = some T) :
    nameCount st l p T < nameCount st l d T := by
  unfold nameCount
  have hlt := (List.getElem?_eq_some_iff.mp hv).1
  have h1 : l.take (p + 1) = l.take p ++ [v] := by
    rw [List.take_add_one, hv]; rfl
  have h2 : (l.take (p + 1)).countP (fun v => decide (st.varTy v = some T)) = (l.take p).countP (fun v => decide (st.varTy v = some T)) + 1 := by
    rw [h1, List.countP_append]; simp [hT]
  have h3 : (l.take (p + 1)).countP (fun v => decide (st.varTy v = some T)) ≤ (l.take d).countP (fun v => decide (st.varTy v = some T)) := by
    apply List.Sublist.countP_le
    rw [show l.take (p + 1) = (l.take d).take (p + 1) by rw [List.take_take, Nat.min_eq_left hp]]
    exact List.take_sublist _ _
  omega

theorem varTy_of_view {st : Store} {v : Handle} {i : Nat} {T : Handle} (h : st.viewE? v = some (.fvar i T)) : st.varTy v = some T := by
  unfold Store.varTy; rw [h]

/-! ## The opening -/

theorem open_bind_ok {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β} (h : (x >>= f) s = .ok (r, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => obtain ⟨a, s₁⟩ := p; rw [hx] at h; exact ⟨a, s₁, rfl, h⟩

theorem open_runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {a : α} (h : Red.runW f s = .ok (a, s')) :
    ∃ st', f s.store = some (a, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW at h
  obtain ⟨s₁, s₂, h1, h2⟩ := open_bind_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
  cases hf : f s.store with
  | none => rw [hf] at h2; cases h2
  | some p =>
    obtain ⟨b, st'⟩ := p
    rw [hf] at h2
    have h3 : (.ok (b, { s with store := st' }) : Except Stop (α × RState)) = .ok (a, s') := h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h3)
    exact ⟨st', rfl, rfl⟩

/-- A variable's node is made. -/
theorem mkE_fvar_ok {s₀ s₁ : RState} {i : Nat} {T v : Handle} {DOM : Expr} (hs : KOKL P env fe s₀) (hT : s₀.store.decodeE T = some DOM)
    (hr : Red.mkE (.fvar i T) s₀ = .ok (v, s₁)) :
    KOKL P env fe s₁ ∧ s₀.store.Ext s₁.store ∧ s₁.store.viewE? v = some (.fvar i T) ∧ s₁.opened = s₀.opened := by
  obtain ⟨st', h1, rfl⟩ := open_runW_ok hr
  have hk : s₀.store.KidsOK (.e (.fvar i T)) := by simp only [Store.KidsOK, hT, Option.isSome_some]
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec hs.wf hk h1
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf hk h1), hX, viewE_of_node hN, rfl⟩

/-- **What an opening gives**: the invariant, the terms that were well scoped, the variable. -/
structure OpenOK (P env : Env) (fe : EnvV) (s₀ s₁ : RState) (d : Nat) (v : Handle) (DOM : Expr) : Prop where
  ok : KOKL P env fe s₁
  ext : (s₀.store.withCtx s₁.store.ctx).Ext s₁.store
  low : d < 2 ^ 29
  same : ∀ p, p < d → s₁.store.ctx[p]?.getD 0 = s₀.store.ctx[p]?.getD 0
  entry : ∀ p w, s₀.store.ctx[p]? = some w → p < d → w ≠ 0 → s₁.store.ctx[p]? = some w
  var : s₁.store.decodeE v = some (.fvar d DOM)
  /-- the variable has a name and its node stands at the place `d`; from the depth 65,536 on it has the number `d` -/
  place : (d < 65536 ∧ s₁.store.ctx.idxOf? v = some d ∧ v ≠ 0 ∧ ∃ k T, s₁.store.viewE? v = some (.fvar k T) ∧ 2 ^ 29 ≤ k) ∨
    (65536 ≤ d ∧ ∃ T, s₁.store.viewE? v = some (.fvar d T))
  older : ∀ p w, s₀.store.ctx.idxOf? w = some p → p < d → w ≠ 0 → s₁.store.ctx.idxOf? w = some p

/-- A term that was well scoped at the depth is what it was. -/
theorem OpenOK.keep {s₀ s₁ : RState} {d : Nat} {v : Handle} {DOM : Expr} (h : OpenOK P env fe s₀ s₁ d v DOM) (hwf : s₀.store.WF) {g : Handle} {E : Expr}
    (hd : s₀.store.decodeE g = some E) (hw : Expr.WScoped d E) : s₁.store.decodeE g = some E :=
  decodeE_ext h.ext (decode_agree (G := s₀.store.ctx) hwf (Nat.le_of_lt h.low) h.same hd hw)

theorem OpenOK.keepL {s₀ s₁ : RState} {d : Nat} {v : Handle} {DOM : Expr} (h : OpenOK P env fe s₀ s₁ d v DOM) {g : Handle} {u : Level}
    (hd : s₀.store.decodeL g = some u) : s₁.store.decodeL g = some u := decodeL_ext h.ext (by rw [decodeL_withCtx]; exact hd)

theorem OpenOK.lows {s₀ s₁ : RState} {d : Nat} {v : Handle} {DOM : Expr} (h : OpenOK P env fe s₀ s₁ d v DOM) (l : List Nat) (p : BitVec 32) :
    OpenOK P env fe s₀ { s₁ with lows := l, hm := { s₁.hm with w := { s₁.hm.w with mqPlace := p } } } d v DOM :=
  ⟨{ toKOK := { h.ok.toKOK with }, lok := { h.ok.lok with } }, h.ext, h.low, h.same, h.entry, h.var, h.place, h.older⟩

/-- The context behind an opening: below `d` nothing changes. -/
theorem open_same (l : List Handle) (d : Nat) (v : Handle) : ∀ p, p < d → (padTo l d ++ [v])[p]?.getD 0 = l[p]?.getD 0 := fun p hp => by
  rw [snoc_get_lt (padTo_length l d) hp, padTo_get _ hp]

theorem open_entry (l : List Handle) (d : Nat) (v : Handle) {p : Nat} {w : Handle} (hp : l[p]? = some w) (hpd : p < d) : (padTo l d ++ [v])[p]? = some w := by
  have hlen := padTo_length l d
  rw [snoc_get_lt hlen hpd]
  have h1 := padTo_get l hpd
  rw [hp, Option.getD_some] at h1
  have h2 : p < (padTo l d).length := by rw [hlen]; exact hpd
  rw [List.getElem?_eq_getElem h2, Option.getD_some] at h1
  rw [List.getElem?_eq_getElem h2, h1]

/-- The step of an opening below the depth 65,536: the variable `v` (number `i`) is put at the place `d`. -/
theorem open_put (henv : EnvWF env) {s : RState} {d i : Nat} {T v : Handle} {DOM : Expr} {O : List Handle} (hs : KOKL P env fe s)
    (hlow : d < 65536) (hi : 2 ^ 29 ≤ i) (hT : s.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM) (hv : s.store.viewE? v = some (.fvar i T))
    (hO : OpenedOK s.store O) (hold : ∀ p w, p < 65536 → s.opened[p]? = some w → p < d → O[p]? = some w) (hnew : O[d]? = some v)
    (hfresh : ∀ p, p < d → s.store.ctx[p]? ≠ some v) :
    OpenOK P env fe s { s with store := s.store.withCtx (padTo s.store.ctx d ++ [v]), opened := O } d v DOM := by
  have hv0 : v ≠ 0 := Nat.ne_of_gt (viewE_pos hs.wf hv)
  have hlen := padTo_length s.store.ctx d
  have hG : CtxOK (s.store.withCtx (padTo s.store.ctx d ++ [v])) O := by
    refine ⟨fun p w hp h0 => ?_, ?_⟩
    · rcases snoc_get_some hlen hp with ⟨hpd, h1⟩ | ⟨rfl, rfl⟩
      · obtain ⟨-, h2⟩ := padTo_entry h1 h0
        obtain ⟨h3, h4⟩ := hs.names.entry p w h2 h0
        exact ⟨h3, hold p w h3 h4 hpd⟩
      · exact ⟨hlow, hnew⟩
    · show (padTo s.store.ctx d ++ [v]).length ≤ 2 ^ 29
      rw [List.length_append, hlen]; simp only [List.length_cons, List.length_nil]; omega
  have hsame := open_same s.store.ctx d v
  have hok := hs.withNames henv hO hG
  have hnone : ∀ p : Nat, (padTo s.store.ctx d)[p]? ≠ some v := fun p hp => by
    obtain ⟨hpd, h3⟩ := padTo_entry hp hv0
    exact hfresh p hpd h3
  refine ⟨hok, Store.Ext.refl _, by omega, hsame, fun p w hp hpd h0 => open_entry _ d v hp hpd, ?_,
    Or.inl ⟨hlow, idxOf_snoc hlen hnone, hv0, i, T, hv, hi⟩, fun p w h1 h2 h3 => idxOf_padTo h1 h2 h3⟩
  have h1 := decodeE_of_view hok.wf (h := v) (v := .fvar i T) hv
  simp only at h1
  rw [h1]
  have h2 : (s.store.withCtx (padTo s.store.ctx d ++ [v])).decodeE T = some DOM :=
    decode_agree (G := s.store.ctx) hs.wf (by omega) hsame hT hw
  show ((s.store.withCtx (padTo s.store.ctx d ++ [v])).decodeE T).map (Expr.fvar (numIn (padTo s.store.ctx d ++ [v]) v i)) = _
  rw [h2, numIn_snoc hlen hi hnone]; rfl

/-- The step of an opening from the depth 65,536 on: the variable `v` has the number `d`, and its place is empty. -/
theorem open_hole (henv : EnvWF env) {s : RState} {d : Nat} {T v : Handle} {DOM : Expr} (hs : KOKL P env fe s)
    (hfar : 65536 ≤ d) (hlow : d < 2 ^ 29) (hT : s.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM) (hv : s.store.viewE? v = some (.fvar d T)) :
    OpenOK P env fe s { s with store := s.store.withCtx (padTo s.store.ctx d ++ [0]) } d v DOM := by
  have hlen := padTo_length s.store.ctx d
  have hG : CtxOK (s.store.withCtx (padTo s.store.ctx d ++ [0])) s.opened := by
    refine ⟨fun p w hp h0 => ?_, ?_⟩
    · rcases snoc_get_some hlen hp with ⟨hpd, h1⟩ | ⟨rfl, rfl⟩
      · exact hs.names.entry p w (padTo_entry h1 h0).2 h0
      · exact absurd rfl h0
    · show (padTo s.store.ctx d ++ [0]).length ≤ 2 ^ 29
      rw [List.length_append, hlen]; exact hlow
  have hsame := open_same s.store.ctx d 0
  have hok := hs.withCtx henv hG
  refine ⟨hok, Store.Ext.refl _, hlow, hsame, fun p w hp hpd h0 => open_entry _ d 0 hp hpd, ?_, Or.inr ⟨hfar, T, hv⟩, fun p w h1 h2 h3 => idxOf_padTo h1 h2 h3⟩
  have h1 := decodeE_of_view hok.wf (h := v) (v := .fvar d T) hv
  simp only at h1
  rw [h1]
  have h2 : (s.store.withCtx (padTo s.store.ctx d ++ [0])).decodeE T = some DOM :=
    decode_agree (G := s.store.ctx) hs.wf (Nat.le_of_lt hlow) hsame hT hw
  show ((s.store.withCtx (padTo s.store.ctx d ++ [0])).decodeE T).map (Expr.fvar (numIn (padTo s.store.ctx d ++ [0]) v d)) = _
  rw [h2]
  have h3 : numIn (padTo s.store.ctx d ++ [0]) v d = d := by
    simp only [numIn, hlow, if_true, snoc_get_last hlen, Option.getD_some]
  rw [h3]; rfl

/-- **The opening.** -/
theorem openH_ok (henv : EnvWF env) {first : Bool} {s₀ s₁ : RState} {d : Nat} {T v : Handle} {DOM : Expr} (hs : KOKL P env fe s₀)
    (hT : s₀.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM) (hr : openH d T first s₀ = .ok (v, s₁)) : OpenOK P env fe s₀ s₁ d v DOM := by
  have fin : ∀ {s s' : RState}, s₀.store.Ext s.store → OpenOK P env fe s s' d v DOM → OpenOK P env fe s₀ s' d v DOM := by
    intro s s' hx h
    exact ⟨h.ok, (hx.withCtx _).trans h.ext, h.low, fun p hp => by rw [h.same p hp, hx.ctx], fun p w h1 h2 h3 => h.entry p w (by rw [hx.ctx]; exact h1) h2 h3, h.var, h.place,
      fun p w h1 h2 h3 => h.older p w (by rw [hx.ctx]; exact h1) h2 h3⟩
  unfold openH at hr
  split at hr
  · rename_i hd
    obtain ⟨v₀, s₂, h1, h2⟩ := open_bind_ok hr
    obtain ⟨k2, x2, v2, o2⟩ := mkE_fvar_ok hs hT h1
    obtain ⟨s, s', h0, h2'⟩ := open_bind_ok h2
    obtain ⟨rfl, rfl⟩ : s = s₂ ∧ s' = s₂ := by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj h0); exact ⟨e1.symm, e2.symm⟩
    obtain ⟨w, s₃, h4, h5⟩ := open_bind_ok h2'
    have h6 : (.ok (w, { s₃ with store := s₃.store.withCtx (padTo s₃.store.ctx d ++ [w]), opened := padTo s₃.opened d ++ [w], lows := padTo s₃.lows d ++ [if first then w else min w (s₃.lows[d - 1]?.getD 0)], hm := { s₃.hm with w := { s₃.hm.w with mqPlace := s₃.store.mqPlaceAt s₃.opened s₃.hm.w.mqPlace d w } } }) :
        Except Stop (Handle × RState)) = .ok (v, s₁) := h5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h6)
    have key : KOKL P env fe s₃ ∧ s₀.store.Ext s₃.store ∧ s₃.opened = s₀.opened ∧
        s₃.store.viewE? w = some (.fvar (nameBase + nameCount s₃.store s₃.opened d T) T) := by
      unfold nameNode at h4
      split at h4
      · rename_i hz
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h4)
        exact ⟨k2, x2, o2, by rw [hz]; exact v2⟩
      · obtain ⟨k3, x3, v3, o3⟩ := mkE_fvar_ok k2 (decodeE_ext x2 hT) h4
        refine ⟨k3, x2.trans x3, o3.trans o2, ?_⟩
        rw [o3, nameCount_congr (k2.opened.varTy_ext k2.wf k3.wf x3)]; exact v3
    obtain ⟨k3, x3, o3, v3⟩ := key
    have hlen := padTo_length s₃.opened d
    have hO : OpenedOK s₃.store (padTo s₃.opened d ++ [w]) := by
      refine ⟨by rw [List.length_append, hlen]; exact hd, fun p w hp h0 => ?_⟩
      rcases snoc_get_some hlen hp with ⟨hpd, h1⟩ | ⟨rfl, rfl⟩
      · obtain ⟨-, h2⟩ := padTo_entry h1 h0
        obtain ⟨T', h3⟩ := k3.opened.entry p w h2 h0
        exact ⟨T', by rw [nameCount_padTo k3.wf (Nat.le_of_lt hpd)]; exact h3⟩
      · exact ⟨T, by rw [nameCount_padTo k3.wf (Nat.le_refl _)]; exact v3⟩
    refine (fin x3 (open_put henv k3 hd (by unfold nameBase; omega) (decodeE_ext x3 hT) hw v3 hO (fun p w _ h1 hpd => open_entry _ d _ h1 hpd)
      (snoc_get_last hlen) fun p hpd h1 => ?_)).lows _ _
    have hv0 : w ≠ 0 := Nat.ne_of_gt (viewE_pos k3.wf v3)
    obtain ⟨-, h2⟩ := k3.names.entry p w h1 hv0
    obtain ⟨T', h3⟩ := k3.opened.entry p w h2 hv0
    rw [v3] at h3
    simp only [Option.some.injEq, NodeE.fvar.injEq] at h3
    obtain ⟨h4, rfl⟩ := h3
    have := nameCount_lt hpd h2 (varTy_of_view v3)
    omega
  · rename_i hd
    split at hr
    · rename_i hd2
      obtain ⟨w, s₃, h4, h5⟩ := open_bind_ok hr
      obtain ⟨k3, x3, v3, o3⟩ := mkE_fvar_ok hs hT h4
      have h6 : (.ok (w, { s₃ with store := s₃.store.withCtx (padTo s₃.store.ctx d ++ [0]) }) : Except Stop (Handle × RState)) = .ok (v, s₁) := h5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h6)
      exact fin x3 (open_hole henv k3 (by omega) hd2 (decodeE_ext x3 hT) hw v3)
    · cases hr

/-- **A run under an opened binder, seen from outside.** -/
theorem withOpen_runs {α : Type} (henv : EnvWF env) {first : Bool} {s₀ : RState} {d : Nat} {T : Handle} {DOM : Expr} {body : Handle → RM α} {Q Q' : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hT : s₀.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM)
    (hb : ∀ v s₁, OpenOK P env fe s₀ s₁ d v DOM → RunsA P env fe s₁ (body v) Q')
    (hq : ∀ (st : Store) r, (s₀.store.withCtx st.ctx).Ext st → Q' st r →
      (∀ g E, st.decodeE g = some E → Expr.WScoped d E → (st.withCtx s₀.store.ctx).decodeE g = some E) → Q (st.withCtx s₀.store.ctx) r) :
    RunsA P env fe s₀ (withOpen d T body first) Q := by
  intro r s' hr
  unfold withOpen at hr
  obtain ⟨s, s₀', h0, hr'⟩ := open_bind_ok hr
  clear hr
  have e1 : s = s₀ := (Prod.mk.inj (Except.ok.inj h0)).1.symm
  have e2 : s₀' = s₀ := (Prod.mk.inj (Except.ok.inj h0)).2.symm
  rw [e1, e2] at hr'
  clear e1 e2 h0
  have hr := hr'
  split at hr
  case isFalse => cases hr
  rename_i hlen
  replace hlen : s₀.store.ctx.length ≤ d := hlen.elim id fun h => absurd (h.symm.trans hs.strict) (by decide)
  obtain ⟨v, s₁, h1, hr⟩ := open_bind_ok hr
  obtain ⟨r', s₂, h2, hr⟩ := open_bind_ok hr
  have hO := openH_ok henv hs hT hw h1
  obtain ⟨k2, x2, q2⟩ := hb v s₁ hO r' s₂ h2
  have h3 : (.ok (r', { s₂ with store := s₂.store.withCtx s₀.store.ctx }) : Except Stop (α × RState)) = .ok (r, s') := hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h3)
  have hx : (s₀.store.withCtx s₂.store.ctx).Ext s₂.store := by
    have := hO.ext.trans x2
    rw [← x2.ctx] at this; exact this
  refine ⟨k2.withCtx henv ⟨fun p w hp h0 => ?_, hs.names.len⟩, hx.withCtx s₀.store.ctx, hq s₂.store r' hx q2 fun g E hd hwE => ?_⟩
  · have hpd : p < d := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hp).1 hlen
    exact k2.names.entry p w (by rw [x2.ctx]; exact hO.entry p w hp hpd h0) h0
  · exact decode_agree (G := s₂.store.ctx) k2.wf (Nat.le_of_lt hO.low) (fun p hp => by rw [x2.ctx, hO.same p hp]) hd hwE

end ConLecheX86.Link
