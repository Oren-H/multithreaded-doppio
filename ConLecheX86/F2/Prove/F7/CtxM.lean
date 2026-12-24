import ConLecheX86.M3a.OpenH
import ConLecheX86.M3a.CloseH
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M1.LinkHC
import ConLecheX86.Prove.F11.Strict.Base

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.OpenRun

namespace ConLecheX86.F2.Prove.F7

/-! ## What stands open, put and taken back -/

/-- The state with `G` open. -/
def putCtx (s : RState) (G : List Handle) : RState := { s with store := s.store.withCtx G }

theorem putCtx_self (s : RState) : putCtx s s.store.ctx = s := rfl

/-- What stands open behind the opening of `v` at the depth `d`: from 65,536 on the place is empty. -/
def ctxAt (d : Nat) (v : Handle) (G : List Handle) : List Handle := padTo G d ++ [if d < 65536 then v else 0]

/-- `c`, and behind it `G` stands open. -/
def under {α : Type} (G : List Handle) (c : RM α) : RM α := do
  let r ← c
  setCtx G
  pure r

section Under
variable {α β : Type} {G G' : List Handle} {c : RM α} {s s' : RState}

theorem under_ok {a : α} (h : c s = .ok (a, s')) : under G c s = .ok (a, putCtx s' G) := by
  unfold under; rw [bind_run h]; rfl

theorem under_inv {a : α} (h : under G c s = .ok (a, s')) : ∃ s₁, c s = .ok (a, s₁) ∧ s' = putCtx s₁ G := by
  unfold under at h
  obtain ⟨b, s₁, h1, h⟩ := bind_ok h
  have he : (b, putCtx s₁ G) = (a, s') := Except.ok.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨s₁, h1, rfl⟩

theorem under_congr {c' : RM α} (h : c s = c' s') : under G c s = under G c' s' := by
  show (c s) >>= _ = (c' s') >>= _
  rw [h]

/-- The outer one of two counts. -/
theorem under_under : under G (under G' c) s = under G c s := by
  cases h : c s with
  | error e =>
    have h1 : under G' c s = .error e := by show (c s) >>= _ = _; rw [h]; rfl
    show (under G' c s) >>= _ = (c s) >>= _
    rw [h1, h]
  | ok p => rw [under_ok (G := G') (show c s = .ok (p.1, p.2) from h) |> under_ok, under_ok (show c s = .ok (p.1, p.2) from h)]; rfl

/-- **An opening inside an opened stretch**: the outer count is the one that stands at the end. -/
theorem under_step {c' : RM α} (h : c s = under G' c' s') : under G c s = under G c' s' :=
  (under_congr h).trans under_under

/-- A first step that answers is taken. -/
theorem under_bind {f : α → RM β} {a : α} (h : c s = .ok (a, s')) : under G (c >>= f) s = under G (f a) s' :=
  under_congr (by rw [bind_run h])

end Under

/-! ## A store that grew, other variables open -/

/-- The store only grew; what stands open may be another. -/
def ExtC (st st' : Store) : Prop := (st.withCtx st'.ctx).Ext st'

section Grown
variable {a b c : Store}

theorem ExtC.refl (a : Store) : ExtC a a := Store.Ext.refl a
theorem ExtC.of_ext (h : a.Ext b) : ExtC a b := ⟨h.nodes, h.top, h.cap, rfl⟩
theorem ExtC.trans (h1 : ExtC a b) (h2 : ExtC b c) : ExtC a c := ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, rfl⟩
theorem ExtC.snoc (h1 : ExtC a b) (h2 : b.Ext c) : ExtC a c := h1.trans (.of_ext h2)

/-- Behind the stretch what was open before stands open again. -/
theorem ExtC.back (h : ExtC a b) : a.Ext (b.withCtx a.ctx) := ⟨h.nodes, h.top, h.cap, rfl⟩
theorem ExtC.withCtx (h : ExtC a b) (G : List Handle) : ExtC a (b.withCtx G) := ⟨h.nodes, h.top, h.cap, rfl⟩

theorem ExtC.viewE? (h : ExtC a b) {g : Handle} {v : NodeE} (hv : a.viewE? g = some v) : b.viewE? g = some v :=
  Store.Ext.viewE? h (show (a.withCtx b.ctx).viewE? g = some v from hv)
theorem ExtC.viewL? (h : ExtC a b) {g : Handle} {v : NodeL} (hv : a.viewL? g = some v) : b.viewL? g = some v :=
  Store.Ext.viewL? h (show (a.withCtx b.ctx).viewL? g = some v from hv)

end Grown

/-! ## The opening -/

/-- The names and the nests' least nodes behind the opening of `v` at the depth `d`; `first`: the first variable of its nest. -/
def nameS (first : Bool) (d : Nat) (v : Handle) (s : RState) : RState :=
  if d < 65536 then
    { s with opened := padTo s.opened d ++ [v], lows := padTo s.lows d ++ [if first then v else min v (s.lows[d - 1]?.getD 0)],
             hm := { s.hm with w := { s.hm.w with mqPlace := s.store.mqPlaceAt s.opened s.hm.w.mqPlace d v } } }
  else s

theorem nameS_store (first : Bool) (d : Nat) (v : Handle) (s : RState) : (nameS first d v s).store = s.store := by unfold nameS; split <;> rfl
theorem nameS_strict (first : Bool) (d : Nat) (v : Handle) (s : RState) : (nameS first d v s).strict = s.strict := by unfold nameS; split <;> rfl

/-- What the opening `op` does. `W`: the invariant of the store's form. -/
structure OpenOK (W : Store → Prop) (op : Nat → Handle → Bool → RM Handle) : Prop where
  run : ∀ {d : Nat} {T : Handle} {f : Bool} {s s' : RState} {v : Handle}, W s.store → (s.store.viewE? T).isSome → op d T f s = .ok (v, s') →
    d < 2 ^ 29 ∧ ∃ st k, s.store.Ext st ∧ W st ∧ st.viewE? v = some (.fvar k T) ∧ v ≠ 0 ∧ (65536 ≤ d → k = d) ∧
      s' = putCtx (nameS f d v { s with store := st }) (ctxAt d v s.store.ctx)

/-- **The opening as the machine does it**: the node and the names given; what stands open is as it was. -/
def openC (op : Nat → Handle → Bool → RM Handle) (d : Nat) (T : Handle) (first : Bool) : RM Handle := do
  let s ← get
  under s.store.ctx (op d T first)

/-- `body` under a binder opened by `op`. -/
def withOpenG {α : Type} (op : Nat → Handle → Bool → RM Handle) (d : Nat) (T : Handle) (body : Handle → RM α) (first : Bool := true) : RM α := do
  let s ← get
  if s.store.ctx.length ≤ d ∨ s.strict = false then
    let v ← op d T first
    let r ← body v
    setCtx s.store.ctx
    pure r
  else throw .exhausted

section Open
variable {W : Store → Prop} {op : Nat → Handle → Bool → RM Handle}

/-- What the machine's opening gives. -/
theorem OpenOK.openC (hop : OpenOK W op) {d : Nat} {T v : Handle} {f : Bool} {s s₁ : RState} (hw : W s.store) (hT : (s.store.viewE? T).isSome)
    (h : openC op d T f s = .ok (v, s₁)) :
    d < 2 ^ 29 ∧ op d T f s = .ok (v, putCtx s₁ (ctxAt d v s.store.ctx)) ∧
      ∃ st k, s.store.Ext st ∧ W st ∧ st.viewE? v = some (.fvar k T) ∧ v ≠ 0 ∧ (65536 ≤ d → k = d) ∧ s₁ = nameS f d v { s with store := st } := by
  obtain ⟨s', h1, rfl⟩ := under_inv (show under s.store.ctx (op d T f) s = .ok (v, s₁) from h)
  obtain ⟨hd, st, k, hx, hw', hv, h0, hk, rfl⟩ := hop.run hw hT h1
  refine ⟨hd, h1, st, k, hx, hw', hv, h0, hk, ?_⟩
  show putCtx (nameS f d v { s with store := st }) s.store.ctx = _
  have e : (nameS f d v { s with store := st }).store.ctx = s.store.ctx := by rw [nameS_store]; exact hx.ctx
  rw [← e]; exact putCtx_self _

/-- **A run under an opened binder**: the opening of the machine, then the body with the variable open, then what was open before. -/
theorem withOpenG_eq (hop : OpenOK W op) {α : Type} {d : Nat} {T v : Handle} {f : Bool} {body : Handle → RM α} {s s₁ : RState} (hs : s.strict = false)
    (hw : W s.store) (hT : (s.store.viewE? T).isSome) (h : openC op d T f s = .ok (v, s₁)) :
    withOpenG op d T body f s = under s.store.ctx (body v) (putCtx s₁ (ctxAt d v s.store.ctx)) := by
  have h1 := (hop.openC hw hT h).2.1
  show (if s.store.ctx.length ≤ d ∨ s.strict = false then (do let v ← op d T f; let r ← body v; setCtx s.store.ctx; pure r : RM α)
    else throw Stop.exhausted) s = _
  rw [ite_eq_left (Or.inr hs), bind_run h1]; rfl

/-- **An opening leaves every place below it as it is.** -/
theorem OpenOK.kept (hop : OpenOK W op) {d : Nat} {T v : Handle} {f : Bool} {s s₁ : RState} (hs : s.strict = false) (hw : W s.store)
    (hT : (s.store.viewE? T).isSome) (h : ConLecheX86.F2.Prove.F7.openC op d T f s = .ok (v, s₁)) : Strict.Kept d s s₁ := by
  obtain ⟨-, -, st, k, hx, -, -, -, -, rfl⟩ := hop.openC hw hT h
  refine ⟨(nameS_strict ..).trans hs, ?_, ?_⟩
  · unfold nameS; split
    · exact .padTo _ _ _
    · exact .refl _ _
  · unfold nameS; split
    · exact .padTo _ _ _
    · exact .refl _ _

end Open

/-! ## What the knot's questions leave below their depth -/

/-- **Every question of the knot leaves what is below its depth** (`Strict.St`). -/
structure KnotSt (k : KnotH) : Prop where
  whnfCore : ∀ (c : Bool) (d : Nat) (e : Handle), Strict.St d (k.whnfCore c d e)
  whnf : ∀ (d : Nat) (e : Handle), Strict.St d (k.whnf d e)
  infer : ∀ (d : Nat) (e : Handle), Strict.St d (k.infer d e)
  inferIO : ∀ (d : Nat) (e : Handle), Strict.St d (k.inferIO d e)
  defeq : ∀ (d : Nat) (a b : Handle), Strict.St d (k.defeq d a b)
  defeqE : ∀ (d : Nat) (a b : Handle), Strict.St d (k.defeqE d a b)

/-- A step on the store alone leaves every place. -/
theorem kept_store {s : RState} (hs : s.strict = false) (d : Nat) (st : Store) : Strict.Kept d s { s with store := st } := ⟨hs, .refl _ _, .refl _ _⟩

/-! ## The nest -/

/-- **The nodes `vs` are one nest, opened from the depth `d` on**: `vs[i]` stands at the place `d + i`; the word of that place is no more than any node of the nest up
to it. From the depth 65,536 on a variable's number is its depth. -/
structure NestAt (σ : RState) (d : Nat) (vs : List Handle) : Prop where
  bnd : 0 < vs.length → d + vs.length ≤ 2 ^ 29
  pos : ∀ (i : Nat) (v : Handle), vs[i]? = some v → v ≠ 0
  near : ∀ i v, vs[i]? = some v → d + i < 65536 → σ.opened[d + i]? = some v
  far : ∀ i v, vs[i]? = some v → 65536 ≤ d + i → ∃ T, σ.store.viewE? v = some (.fvar (d + i) T)
  low : ∀ i, i < vs.length → d + i < 65536 → ∃ l, σ.lows[d + i]? = some l ∧ ∀ j v, vs[j]? = some v → j ≤ i → l ≤ v

theorem NestAt.nil (σ : RState) (d : Nat) : NestAt σ d [] :=
  ⟨fun h => absurd h (Nat.lt_irrefl _), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The nest up to a later binder. -/
theorem NestAt.take {σ : RState} {d : Nat} {vs : List Handle} (h : NestAt σ d vs) (n : Nat) : NestAt σ d (vs.take n) := by
  have key : ∀ i v, (vs.take n)[i]? = some v → vs[i]? = some v := fun i v hi => by
    rw [List.getElem?_take] at hi
    split at hi
    · exact hi
    · exact nomatch hi
  refine ⟨fun h0 => by have := h.bnd (by rw [List.length_take] at h0; omega); rw [List.length_take]; omega, fun i v hi => h.pos i v (key i v hi), fun i v hi => h.near i v (key i v hi), fun i v hi => h.far i v (key i v hi), fun i hi hd => ?_⟩
  obtain ⟨l, h1, h2⟩ := h.low i (by rw [List.length_take] at hi; omega) hd
  exact ⟨l, h1, fun j v hj => h2 j v (key j v hj)⟩

/-- **A run at a depth above the nest leaves it a nest.** -/
theorem NestAt.keep {σ σ' : RState} {d e : Nat} {vs : List Handle} (h : NestAt σ d vs) (hk : Strict.Kept e σ σ') (he : d + vs.length ≤ e)
    (hx : ∀ g v, σ.store.viewE? g = some v → σ'.store.viewE? g = some v) : NestAt σ' d vs := by
  have hl : ∀ i v, vs[i]? = some v → i < vs.length := fun i v hi => (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨h.bnd, h.pos, fun i v hi hd => hk.opened.get (by have := hl i v hi; omega) (h.near i v hi hd), fun i v hi hd => ?_, fun i hi hd => ?_⟩
  · obtain ⟨T, h1⟩ := h.far i v hi hd
    exact ⟨T, hx _ _ h1⟩
  · obtain ⟨l, h1, h2⟩ := h.low i hi hd
    exact ⟨l, hk.lows.get (by omega) h1, h2⟩

theorem NestAt.putCtx {σ : RState} {d : Nat} {vs : List Handle} (h : NestAt σ d vs) (G : List Handle) : NestAt (putCtx σ G) d vs := ⟨h.bnd, h.pos, h.near, h.far, h.low⟩

/-- What an opening asks where its variable is not the first of its nest: the place below it holds one. -/
def AfterOne (σ : RState) (d : Nat) (first : Bool) : Prop :=
  first = false → 0 < d ∧ (d ≤ 65536 → ∃ u, σ.opened[d - 1]? = some u ∧ u ≠ 0)

theorem AfterOne.first (σ : RState) (d : Nat) : AfterOne σ d true := fun h => nomatch h

theorem NestAt.afterOne {σ : RState} {d : Nat} {vs : List Handle} (h : NestAt σ d vs) {f : Bool} (hf : f = false → vs ≠ []) : AfterOne σ (d + vs.length) f := fun he => by
  have h1 : 0 < vs.length := List.length_pos_iff.mpr (hf he)
  refine ⟨by omega, fun h2 => ⟨vs[vs.length - 1], ?_, h.pos _ _ (List.getElem?_eq_getElem (by omega))⟩⟩
  rw [show d + vs.length - 1 = d + (vs.length - 1) by omega]
  exact h.near _ _ (List.getElem?_eq_getElem (by omega)) (by omega)

theorem padTo_len (l : List Handle) (d : Nat) : (padTo l d).length = d := by
  simp only [padTo, List.length_append, List.length_take, List.length_replicate]; omega

/-- **The next variable of the nest** (or its first one). -/
theorem NestAt.next {W : Store → Prop} {op : Nat → Handle → Bool → RM Handle} (hop : OpenOK W op) {σ σ₁ : RState} {d : Nat} {vs : List Handle} {T v : Handle} {f : Bool}
    (h : NestAt σ d vs) (hs : σ.strict = false) (hw : W σ.store) (hT : (σ.store.viewE? T).isSome)
    (hr : openC op (d + vs.length) T f σ = .ok (v, σ₁)) (hf : f = true → vs = []) : NestAt σ₁ d (vs ++ [v]) := by
  have hk := hop.kept hs hw hT hr
  obtain ⟨hlt, -, st, k, hx, -, hv, hv0, hkd, e⟩ := hop.openC hw hT hr
  have h0 : NestAt σ₁ d vs := h.keep hk (Nat.le_refl _) fun g v hg => by
    rw [e, nameS_store]; exact hx.viewE? hg
  have last : ∀ i w, (vs ++ [v])[i]? = some w → vs[i]? = some w ∨ (i = vs.length ∧ w = v) := fun i w hi => by
    rcases Nat.lt_trichotomy i vs.length with h1 | h1 | h1
    · exact .inl (by rw [List.getElem?_append_left h1] at hi; exact hi)
    · subst h1
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      exact .inr ⟨rfl, (Option.some.inj hi).symm⟩
    · rw [List.getElem?_eq_none (by rw [List.length_append]; exact h1)] at hi; exact nomatch hi
  refine ⟨fun _ => by rw [List.length_append, List.length_singleton]; omega, fun i w hi => ?_, fun i w hi hd => ?_, fun i w hi hd => ?_, fun i hi hd => ?_⟩
  · rcases last i w hi with h1 | ⟨-, rfl⟩
    · exact h.pos i w h1
    · exact hv0
  · rcases last i w hi with h1 | ⟨rfl, rfl⟩
    · exact h0.near i w h1 hd
    · rw [e]; unfold nameS; rw [ite_eq_left hd]
      show (padTo σ.opened (d + vs.length) ++ [w])[d + vs.length]? = some w
      rw [List.getElem?_append_right (by rw [padTo_len]; exact Nat.le_refl _), padTo_len, Nat.sub_self]; rfl
  · rcases last i w hi with h1 | ⟨rfl, rfl⟩
    · exact h0.far i w h1 hd
    · exact ⟨T, by rw [e, nameS_store]; rw [hkd hd] at hv; exact hv⟩
  · rcases Nat.lt_or_ge i vs.length with h1 | h1
    · obtain ⟨l, h2, h3⟩ := h0.low i h1 hd
      refine ⟨l, h2, fun j w hj hji => ?_⟩
      rcases last j w hj with h4 | ⟨rfl, -⟩
      · exact h3 j w h4 hji
      · omega
    · obtain rfl : i = vs.length := by rw [List.length_append, List.length_singleton] at hi; omega
      refine ⟨if f then v else min v (σ.lows[d + vs.length - 1]?.getD 0), ?_, fun j w hj _ => ?_⟩
      · rw [e]; unfold nameS; rw [ite_eq_left hd]
        show (padTo σ.lows (d + vs.length) ++ [_])[d + vs.length]? = some _
        rw [List.getElem?_append_right (by rw [padTo_len]; exact Nat.le_refl _), padTo_len, Nat.sub_self]; rfl
      · rcases last j w hj with h4 | ⟨-, rfl⟩
        · have h5 := (List.getElem?_eq_some_iff.mp h4).1
          cases f with
          | true => rw [hf rfl] at h5; exact absurd h5 (Nat.not_lt_zero _)
          | false =>
            obtain ⟨l, h2, h3⟩ := h.low (vs.length - 1) (by omega) (by omega)
            rw [show d + vs.length - 1 = d + (vs.length - 1) by omega, h2]
            exact Nat.le_trans (Nat.min_le_right _ _) (h3 j w h4 (by omega))
        · cases f with
          | true => exact Nat.le_refl _
          | false => exact Nat.min_le_left _ _

/-- A step that makes the node of a variable. `W`: the invariant of the store's form. -/
def MakesVar (W : Store → Prop) (mk : NodeE → RM Handle) : Prop :=
  ∀ {i : Nat} {T v : Handle} {s s' : RState}, W s.store → (s.store.viewE? T).isSome → mk (.fvar i T) s = .ok (v, s') →
    ∃ st, s.store.Ext st ∧ W st ∧ st.viewE? v = some (.fvar i T) ∧ v ≠ 0 ∧ s' = { s with store := st }

/-- **`openH` over any maker of nodes** is an opening. -/
theorem OpenOK.of_mk {W : Store → Prop} {mk : NodeE → RM Handle} (hmk : MakesVar W mk) :
    OpenOK W (fun d T first => do
      if d < 65536 then
        let v₀ ← mk (.fvar nameBase T)
        let s ← get
        let v ← (if nameCount s.store s.opened d T = 0 then pure v₀ else mk (.fvar (nameBase + nameCount s.store s.opened d T) T))
        putName first d v
        pure v
      else if d < 2 ^ 29 then
        let v ← mk (.fvar d T)
        putHole d
        pure v
      else throw .exhausted) := by
  refine ⟨@fun d T f s s' v hw hT h => ?_⟩
  split at h
  · rename_i hd
    obtain ⟨v₀, s₁, h1, h⟩ := bind_ok h
    obtain ⟨st₁, x1, w1, n1, z1, rfl⟩ := hmk hw hT h1
    obtain ⟨t, s₂, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ : t = { s with store := st₁ } ∧ s₂ = { s with store := st₁ } := by
      have := Prod.mk.inj (Except.ok.inj h2); exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨w, s₃, h3, h⟩ := bind_ok h
    have he : (w, putCtx (nameS f d w s₃) (padTo s₃.store.ctx d ++ [w])) = (v, s') := by
      have h4 : (.ok (w, { s₃ with
          store := s₃.store.withCtx (padTo s₃.store.ctx d ++ [w])
          opened := padTo s₃.opened d ++ [w]
          lows := padTo s₃.lows d ++ [if f then w else min w (s₃.lows[d - 1]?.getD 0)]
          hm := { s₃.hm with w := { s₃.hm.w with mqPlace := s₃.store.mqPlaceAt s₃.opened s₃.hm.w.mqPlace d w } } }) : Except Stop (Handle × RState)) = .ok (v, s') := h
      have h5 := Except.ok.inj h4
      rw [← h5]; unfold nameS; rw [ite_eq_left hd]; rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have key : ∃ st k, s.store.Ext st ∧ W st ∧ st.viewE? w = some (.fvar k T) ∧ w ≠ 0 ∧ s₃ = { s with store := st } := by
      split at h3
      · obtain ⟨rfl, rfl⟩ := pure_ok h3
        exact ⟨st₁, _, x1, w1, n1, z1, rfl⟩
      · obtain ⟨st₂, x2, w2, n2, z2, rfl⟩ := hmk w1 (by
          obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hT
          rw [x1.viewE? ht]; rfl) h3
        exact ⟨st₂, _, x1.trans x2, w2, n2, z2, rfl⟩
    obtain ⟨st, k, hx, hw', hn, hz, rfl⟩ := key
    refine ⟨by omega, st, k, hx, hw', hn, hz, fun h => absurd hd (by omega), ?_⟩
    show putCtx _ (padTo st.ctx d ++ [w]) = putCtx _ (ctxAt d w s.store.ctx)
    unfold ctxAt; rw [ite_eq_left hd, hx.ctx]
  · rename_i hd
    split at h
    · rename_i hd2
      obtain ⟨w, s₁, h1, h⟩ := bind_ok h
      obtain ⟨st, hx, hw', hn, hz, rfl⟩ := hmk hw hT h1
      have h4 : (w, putCtx { s with store := st } (padTo st.ctx d ++ [0])) = (v, s') := Except.ok.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      refine ⟨hd2, st, d, hx, hw', hn, hz, fun _ => rfl, ?_⟩
      unfold nameS ctxAt; rw [ite_eq_right hd, ite_eq_right hd, hx.ctx]
    · exact nomatch h

/-- A step that changes the store alone leaves a nest a nest. -/
theorem NestAt.step {σ σ' : RState} {d : Nat} {vs : List Handle} (h : NestAt σ d vs) (hs : σ.strict = false) (hr : ∃ st, σ' = { σ with store := st })
    (hx : σ.store.Ext σ'.store) : NestAt σ' d vs := by
  obtain ⟨st, rfl⟩ := hr
  exact h.keep (kept_store hs _ _) (Nat.le_refl _) fun _ _ hv => hx.viewE? hv

/-- **What stands behind an opening**, the new variable open: the nest one longer, the store grown, the variable's node. -/
theorem OpenOK.opened {W : Store → Prop} {op : Nat → Handle → Bool → RM Handle} (hop : OpenOK W op) {σ σ' : RState} {d : Nat} {vs : List Handle} {T v : Handle} {f : Bool}
    (h : NestAt σ d vs) (hs : σ.strict = false) (hw : W σ.store) (hT : (σ.store.viewE? T).isSome)
    (hr : ConLecheX86.F2.Prove.F7.openC op (d + vs.length) T f σ = .ok (v, σ')) (hf : f = true → vs = []) :
    d + vs.length < 2 ^ 29 ∧ ExtC σ.store (putCtx σ' (ctxAt (d + vs.length) v σ.store.ctx)).store ∧
      NestAt (putCtx σ' (ctxAt (d + vs.length) v σ.store.ctx)) d (vs ++ [v]) ∧
      ∃ k, (putCtx σ' (ctxAt (d + vs.length) v σ.store.ctx)).store.viewE? v = some (.fvar k T) := by
  have hn := (h.next hop hs hw hT hr hf).putCtx (ctxAt (d + vs.length) v σ.store.ctx)
  obtain ⟨hd, -, st, k, hx, -, hv, -, -, rfl⟩ := hop.openC hw hT hr
  refine ⟨hd, ?_, hn, k, ?_⟩
  · refine ExtC.withCtx (b := (nameS f (d + vs.length) v { σ with store := st }).store) ?_ _
    rw [nameS_store]; exact .of_ext hx
  · show (nameS f (d + vs.length) v { σ with store := st }).store.viewE? v = _
    rw [nameS_store]; exact hv

/-- The first variable of a nest. -/
theorem OpenOK.opened1 {W : Store → Prop} {op : Nat → Handle → Bool → RM Handle} (hop : OpenOK W op) {σ σ' : RState} {d : Nat} {T v : Handle}
    (hs : σ.strict = false) (hw : W σ.store) (hT : (σ.store.viewE? T).isSome) (hr : ConLecheX86.F2.Prove.F7.openC op d T true σ = .ok (v, σ')) :
    d < 2 ^ 29 ∧ ExtC σ.store (putCtx σ' (ctxAt d v σ.store.ctx)).store ∧ NestAt (putCtx σ' (ctxAt d v σ.store.ctx)) d [v] ∧
      ∃ k, (putCtx σ' (ctxAt d v σ.store.ctx)).store.viewE? v = some (.fvar k T) :=
  hop.opened (NestAt.nil σ d) hs hw hT hr fun _ => rfl

end ConLecheX86.F2.Prove.F7
