module

public import ConLecheX86.F2.Models.Head.Zero
import all ConLecheX86.F2.Models.Head.Force

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

section

variable {fe : EnvV} {lr : Handle → Handle → Array Handle → RM Handle} {A : Area} {σ σ' : RState} {lo bt hi : Nat}

theorem inst_spec (hlr : LrOK (LvS fe) lr) {t : Handle} {e : Nat} {v : Handle × Area} (hr : wmInstH lr A t e σ = .ok (v, σ')) (hwf : σ.store.WF) (hw : A.Wf)
    (h : Hd fe σ.store A lo bt hi 0 t e) : Built GdS (LvS fe) bt A σ v.2 σ' ∧ Clo σ'.store v.1 := by
  obtain ⟨T, T', h1, -⟩ := h.dec
  obtain ⟨V, hl, hV⟩ := env_of_slots h.top h.sl
  have hg : GdS V.length T := (gdS_iff hwf h1 h.sat).mpr (by omega)
  obtain ⟨hB, hd⟩ := (all_spec (relOK_safe fe) hlr).2.2.2 _ _ _ _ _ _ hr _ _ _ hwf hw h1 h.sat hV hg
  exact ⟨hB, .ofDec hB.wf hd ((relOK_safe fe).inst V T (hV.good (relOK_safe fe).inst) hg)⟩

theorem instL_spec (hlr : LrOK (LvS fe) lr) {t L : Handle} {e : Nat} {v : Handle × Area} (hr : wmInstLH lr A t e L σ = .ok (v, σ')) (hwf : σ.store.WF) (hw : A.Wf)
    (h : Hd fe σ.store A lo bt hi L t e) : Built GdS (LvS fe) bt A σ v.2 σ' ∧ Clo σ'.store v.1 := by
  obtain ⟨T, T', h1, h2⟩ := h.dec
  obtain ⟨V, hl, hV⟩ := env_of_slots h.top h.sl
  have hg : GdS V.length T' := (gdS_lv h2).mpr ((gdS_iff hwf h1 h.sat).mpr (by omega))
  obtain ⟨hB, hd⟩ := (all_spec (relOK_safe fe) hlr).2.1 _ _ _ _ _ _ _ hr _ _ _ _ hwf hw h1 h.sat h2 hV hg
  exact ⟨hB, .ofDec hB.wf hd ((relOK_safe fe).inst V T' (hV.good (relOK_safe fe).inst) hg)⟩

theorem force_spec' (hlr : LrOK (LvS fe) lr) {i : Nat} {v : Handle × Area} (hr : wmForceH lr A i σ = .ok (v, σ')) (hwf : σ.store.WF) (hw : A.Wf)
    (h : Sl fe σ.store A lo bt hi i) : Built GdS (LvS fe) bt A σ v.2 σ' ∧ Clo σ'.store v.1 := by
  obtain ⟨X, h⟩ := h
  obtain ⟨hB, hd, -, -⟩ := (all_spec (relOK_safe fe) hlr).1 _ _ _ _ _ hr _ _ hwf hw h
  exact ⟨hB, .ofDec hB.wf hd (h.good (relOK_safe fe).inst)⟩

theorem RR.use {α : Type} {R : α → α → RState → Prop} {x y : RM α} {v : α} (hr : x σ = .ok (v, σ')) (H : RR R x y σ) : ∃ v', y σ = .ok (v', σ') ∧ R v v' σ' := H v σ' hr

/-- The handles below a top. -/
theorem hsBelow_eq {st : Store} {E O : Nat → Prop} {A₁ A₂ : Area} (h : Sim st E O A₁ A₂) {e n : Nat} (hn : n ≤ e) (hE : ∀ j, j < n → E (e - 1 - j)) :
    A₂.hsBelow e n = A₁.hsBelow e n := by
  unfold Area.hsBelow
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk := List.mem_range.mp hk
  have := h.hEq (hE (n - 1 - k) (by omega))
  rw [show e - 1 - (n - 1 - k) = e - n + k by omega] at this
  exact this

/-- **The four functions over two areas**, all at once: the first run, that of an approximation, is one of the function itself; and the function over the other
area answers alike. -/
theorem all_zero (hlr : LrOK (LvS fe) lr) :
    (∀ (A : Area) (i : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmForceH lr A i σ = .ok (v, σ') → wmForceH lr A i σ = .ok (v, σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → Sl fe σ.store A lo bt hi i → Sim st E O A A₂ → E i →
        ∃ v', wmForceH lr A₂ i σ = .ok (v', σ') ∧ QR st E O v v' σ') ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (L : Handle) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstLH lr A t e L σ = .ok (v, σ') →
      wmInstLH lr A t e L σ = .ok (v, σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → Hd fe σ.store A lo bt hi L t e → Sim st E O A A₂ →
        (st.decodeE t).isSome → Cov st E t e → ∃ v', wmInstLH lr A₂ t e L σ = .ok (v', σ') ∧ QR st E O v v' σ') ∧
    (∀ (A : Area) (e n : Nat) (σ : RState) (A' : Area) (σ' : RState), wmSlotsH lr A e n σ = .ok (A', σ') → wmSlotsH lr A e n σ = .ok (A', σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → (∀ j, j < n → Sl fe σ.store A lo bt hi (e - 1 - j)) →
        Sim st E O A A₂ → (∀ j, j < n → E (e - 1 - j)) → ∃ A₂', wmSlotsH lr A₂ e n σ = .ok (A₂', σ') ∧ Sim st E O A' A₂') ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstH lr A t e σ = .ok (v, σ') → wmInstH lr A t e σ = .ok (v, σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → Hd fe σ.store A lo bt hi 0 t e → Sim st E O A A₂ →
        (st.decodeE t).isSome → Cov st E t e → ∃ v', wmInstH lr A₂ t e σ = .ok (v', σ') ∧ QR st E O v v' σ') := by
  refine wmForceH.mutual_fixpoint_induct lr
    (fun f => ∀ (A : Area) (i : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), f A i σ = .ok (v, σ') → wmForceH lr A i σ = .ok (v, σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → Sl fe σ.store A lo bt hi i → Sim st E O A A₂ → E i →
        ∃ v', wmForceH lr A₂ i σ = .ok (v', σ') ∧ QR st E O v v' σ')
    (fun f => ∀ (A : Area) (t : Handle) (e : Nat) (L : Handle) (σ : RState) (v : Handle × Area) (σ' : RState), f A t e L σ = .ok (v, σ') →
      wmInstLH lr A t e L σ = .ok (v, σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → Hd fe σ.store A lo bt hi L t e → Sim st E O A A₂ →
        (st.decodeE t).isSome → Cov st E t e → ∃ v', wmInstLH lr A₂ t e L σ = .ok (v', σ') ∧ QR st E O v v' σ')
    (fun f => ∀ (A : Area) (e n : Nat) (σ : RState) (A' : Area) (σ' : RState), f A e n σ = .ok (A', σ') → wmSlotsH lr A e n σ = .ok (A', σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → (∀ j, j < n → Sl fe σ.store A lo bt hi (e - 1 - j)) →
        Sim st E O A A₂ → (∀ j, j < n → E (e - 1 - j)) → ∃ A₂', wmSlotsH lr A₂ e n σ = .ok (A₂', σ') ∧ Sim st E O A' A₂')
    (fun f => ∀ (A : Area) (t : Handle) (e : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), f A t e σ = .ok (v, σ') → wmInstH lr A t e σ = .ok (v, σ') ∧
      ∀ (st : Store) (E O : Nat → Prop) (A₂ : Area) (lo bt hi : Nat), st.Ext σ.store → σ.store.WF → A.Wf → Hd fe σ.store A lo bt hi 0 t e → Sim st E O A A₂ →
        (st.decodeE t).isSome → Cov st E t e → ∃ v', wmInstH lr A₂ t e σ = .ok (v', σ') ∧ QR st E O v v' σ')
    (RM.admissible_runs2 _) (RM.admissible_runs4 _) (RM.admissible_runs3 _) (RM.admissible_runs3 _) ?_ ?_ ?_ ?_
  · intro fL fI ihL ihI A i σ v σ' hr
    have real : wmForceH lr A i σ = .ok (v, σ') := by
      obtain ⟨v', h1, rfl⟩ := RR.use (R := fun a b _ => b = a) (y := wmForceH lr A i) hr (by
        rw [wmForceH_eq]
        refine .ite (fun _ => .refl fun _ _ _ => rfl) (fun _ => .ite (fun _ => .refl fun _ _ _ => rfl) (fun _ => ?_))
        dsimp only
        refine .ite (fun _ => ?_) (fun _ => ?_)
        · refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, (ihI _ _ _ _ _ _ h).1, rfl⟩) fun q q' σ₁ _ hq => ?_
          subst hq; exact .refl fun _ _ _ => rfl
        · refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, (ihL _ _ _ _ _ _ _ h).1, rfl⟩) fun q q' σ₁ _ hq => ?_
          subst hq; exact .refl fun _ _ _ => rfl
        )
      exact h1
    refine ⟨real, fun st E O A₂ lo bt hi hst hwf hw hsl hs hE => ?_⟩
    refine RR.use (R := QR st E O) (y := wmForceH lr A₂ i) hr ?_
    · rw [wmForceH_eq, hs.hEq hE]
      refine .ite (fun _ => .pure ⟨rfl, hs⟩) (fun g => ?_)
      have g0 : A.h i = 0 := Decidable.not_not.mp g
      have ho : O (A.p i) := ((hs.slot hE).2.2 g0).2
      obtain ⟨r1, r2, r3, r4⟩ := hs.recEq ho
      rw [hs.pEq hE g0, r1, r2, r3, r4]
      obtain ⟨p1, p2, p3⟩ := hs.place ho
      refine .ite (fun hrh => .pure ⟨rfl, hs.setH' hE hrh (Area.r_lt _ _ _)⟩) (fun _ => ?_)
      obtain ⟨X, hsl⟩ := hsl
      cases hsl with
      | node _ g' _ _ => exact absurd g0 g'
      | rcd _ _ hq hp hrec =>
        obtain ⟨hh, -⟩ := hrec.hd hwf
        have fin : ∀ {q q' : Handle × Area} {σ₁ : RState}, QR st E O q q' σ₁ ∧ Built GdS (LvS fe) bt A σ q.2 σ₁ ∧ Clo σ₁.store q.1 →
            RR (QR st E O) (pure (q.1, (q.2.setR (A.p i) 2 q.1).setH i q.1)) (pure (q'.1, (q'.2.setR (A.p i) 2 q'.1).setH i q'.1)) σ₁ := by
          rintro q q' σ₁ ⟨⟨e1, s1⟩, hB, hc⟩
          obtain ⟨b1, b2⟩ := clo_bounds hB.wf hc
          rw [e1]
          exact .pure ⟨rfl, (s1.setRh (s1.place ho).1).setH' hE b1 b2⟩
        dsimp only
        refine .ite (fun hl => ?_) (fun _ => ?_)
        · refine .bind (Q := fun q q' σ₁ => QR st E O q q' σ₁ ∧ Built GdS (LvS fe) bt A σ q.2 σ₁ ∧ Clo σ₁.store q.1) (fun v σ' h => ?_) fun q q' σ₁ _ hq => fin hq
          rw [hl] at hh
          obtain ⟨k1, k2⟩ := ihI _ _ _ _ _ _ h
          obtain ⟨v', k3, k4⟩ := k2 st E O A₂ lo bt (A.p i) hst hwf hw hh hs p2 p3
          exact ⟨v', k3, k4, inst_spec hlr k1 hwf hw hh⟩
        · refine .bind (Q := fun q q' σ₁ => QR st E O q q' σ₁ ∧ Built GdS (LvS fe) bt A σ q.2 σ₁ ∧ Clo σ₁.store q.1) (fun v σ' h => ?_) fun q q' σ₁ _ hq => fin hq
          obtain ⟨k1, k2⟩ := ihL _ _ _ _ _ _ _ h
          obtain ⟨v', k3, k4⟩ := k2 st E O A₂ lo bt (A.p i) hst hwf hw hh hs p2 p3
          exact ⟨v', k3, k4, instL_spec hlr k1 hwf hw hh⟩
  · intro fS ihS A t e L σ v σ' hr
    have real : wmInstLH lr A t e L σ = .ok (v, σ') := by
      obtain ⟨v', h1, rfl⟩ := RR.use (R := fun a b _ => b = a) (y := wmInstLH lr A t e L) hr (by
        rw [wmInstLH_eq]
        refine .same fun τ σ₁ h1 => ?_
        refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, (ihS _ _ _ _ _ _ h).1, rfl⟩) fun q q' σ₂ _ hq => ?_
        subst hq; exact .refl fun _ _ _ => rfl
        )
      exact h1
    refine ⟨real, fun st E O A₂ lo bt hi hst hwf hw hh hs hd hc => ?_⟩
    refine RR.use (R := QR st E O) (y := wmInstLH lr A₂ t e L) hr ?_
    · rw [wmInstLH_eq]
      refine .same fun τ σ₁ h1 => ?_
      obtain ⟨rfl, e1⟩ : τ = σ ∧ σ₁ = σ := by cases h1; exact ⟨rfl, rfl⟩
      rw [e1]
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hd
      have hE : ∀ j, j < τ.store.lbr t → E (e - 1 - j) := fun j hj => hc j (by rw [lbr_ext hst hT] at hj; exact hj)
      refine .bind (Q := fun a b _ => Sim st E O a b) (fun v σ' h => (ihS _ _ _ _ _ _ h).2 st E O A₂ lo bt hi hst hwf hw hh.sl hs hE) fun q q' σ₂ _ hq => ?_
      rw [hsBelow_eq hq (by have := hh.top; omega) hE]
      exact .same fun r σ₃ _ => .pure ⟨rfl, hq⟩
  · intro fF fS ihF ihS A e n σ A' σ' hr
    have real : wmSlotsH lr A e n σ = .ok (A', σ') := by
      obtain ⟨v', h1, rfl⟩ := RR.use (R := fun a b _ => b = a) (y := wmSlotsH lr A e n) hr (by
        cases n with
        | zero => rw [wmSlotsH_zero]; exact .refl fun _ _ _ => rfl
        | succ n =>
          rw [wmSlotsH_succ]
          refine .ite (fun _ => fun v σ' h => ⟨v, (ihS _ _ _ _ _ _ h).1, rfl⟩) (fun _ => ?_)
          refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, (ihF _ _ _ _ _ h).1, rfl⟩) fun q q' σ₂ _ hq => ?_
          subst hq; exact fun v σ' h => ⟨v, (ihS _ _ _ _ _ _ h).1, rfl⟩
        )
      exact h1
    refine ⟨real, fun st E O A₂ lo bt hi hst hwf hw hsl hs hE => ?_⟩
    refine RR.use (R := fun a b _ => Sim st E O a b) (y := wmSlotsH lr A₂ e n) hr ?_
    ·
      cases n with
      | zero => rw [wmSlotsH_zero]; exact .pure hs
      | succ n =>
        have hix : e - 1 - n = e - (n + 1) := by omega
        have hEn := hE n (by omega)
        have hsn := hsl n (by omega)
        rw [hix] at hEn hsn
        rw [wmSlotsH_succ, hs.hEq hEn]
        refine .ite (fun _ => fun v σ' h => (ihS _ _ _ _ _ _ h).2 st E O A₂ lo bt hi hst hwf hw (fun j hj => hsl j (by omega)) hs (fun j hj => hE j (by omega))) (fun _ => ?_)
        refine .bind (Q := fun q q' σ₁ => QR st E O q q' σ₁ ∧ Built GdS (LvS fe) bt A σ q.2 σ₁) (fun v σ' h => ?_) fun q q' σ₂ _ hq => ?_
        · obtain ⟨k1, k2⟩ := ihF _ _ _ _ _ h
          obtain ⟨v', k3, k4⟩ := k2 st E O A₂ lo bt hi hst hwf hw hsn hs hEn
          exact ⟨v', k3, k4, (force_spec' hlr k1 hwf hw hsn).1⟩
        · obtain ⟨⟨-, s1⟩, hB⟩ := hq
          exact fun v σ' h => (ihS _ _ _ _ _ _ h).2 st E O q'.2 lo bt hi (hst.trans (hB.keep 0).ext) hB.wf hB.awf
            (fun j hj => (hsl j (by omega)).moves (Moves.built hB) (Nat.zero_le _) (Nat.zero_le _)) s1 (fun j hj => hE j (by omega))
  · intro fS ihS A t e σ v σ' hr
    have real : wmInstH lr A t e σ = .ok (v, σ') := by
      obtain ⟨v', h1, rfl⟩ := RR.use (R := fun a b _ => b = a) (y := wmInstH lr A t e) hr (by
        rw [wmInstH_eq]
        refine .same fun τ σ₁ h1 => .ite (fun _ => .refl fun _ _ _ => rfl) (fun _ => ?_)
        refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, (ihS _ _ _ _ _ _ h).1, rfl⟩) fun q q' σ₂ _ hq => ?_
        subst hq; exact .refl fun _ _ _ => rfl
        )
      exact h1
    refine ⟨real, fun st E O A₂ lo bt hi hst hwf hw hh hs hd hc => ?_⟩
    refine RR.use (R := QR st E O) (y := wmInstH lr A₂ t e) hr ?_
    · rw [wmInstH_eq]
      refine .same fun τ σ₁ h1 => ?_
      obtain ⟨rfl, e1⟩ : τ = σ ∧ σ₁ = σ := by cases h1; exact ⟨rfl, rfl⟩
      rw [e1]
      refine .ite (fun _ => .pure ⟨rfl, hs⟩) (fun _ => ?_)
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hd
      have hE : ∀ j, j < τ.store.lbr t → E (e - 1 - j) := fun j hj => hc j (by rw [lbr_ext hst hT] at hj; exact hj)
      refine .bind (Q := fun a b _ => Sim st E O a b) (fun v σ' h => (ihS _ _ _ _ _ _ h).2 st E O A₂ lo bt hi hst hwf hw hh.sl hs hE) fun q q' σ₂ _ hq => ?_
      rw [hsBelow_eq hq (by have := hh.top; omega) hE]
      exact .same fun r σ₃ _ => .pure ⟨rfl, hq⟩

end

/-- **`FnsZero` holds of the routines' models.** -/
theorem fnsZero {P : WmP} {lr : Handle → Handle → Array Handle → RM Handle} (hlr : LrOK (LvS P.fe) lr) (hf : P.C.force = wmForceH lr) (hi : P.C.inst = wmInstH lr) :
    FnsZero P where
  force := fun hst hwf hw hsl hs hE v σ' hr => by
    rw [hf] at hr ⊢
    exact ((all_zero hlr).1 _ _ _ _ _ hr).2 _ _ _ _ _ _ _ hst hwf hw hsl hs hE
  inst := fun hst hwf hw hh hs hd hc v σ' hr => by
    rw [hi] at hr ⊢
    exact ((all_zero hlr).2.2.2 _ _ _ _ _ _ hr).2 _ _ _ _ _ _ _ hst hwf hw hh hs hd hc

end ConLecheX86.Link.Head
