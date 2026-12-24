module

public import ConLecheX86.Names.RenDeep

@[expose] public section

namespace ConLecheX86.Names

open ConLeche ConLeche.Expr

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-- `ρ` tells apart the variables that `P` holds of. -/
def Apart (ρ : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ {i j : Nat}, P i → P j → ρ i = ρ j → i = j

/-- The number of a variable of `e`, also inside the types of variables. -/
def Occ (e : Expr) (i : Nat) : Prop := ∃ l ∈ e.fvarLeaves, l.1 = i

open Classical in
noncomputable def widen (ρ : Nat → Nat) (P : Nat → Prop) (d dr : Nat) (i : Nat) : Nat :=
  if P i ∧ i < d then ρ i else dr + i

theorem widen_good {ρ : Nat → Nat} {P : Nat → Prop} {d dr : Nat} (ha : Apart ρ P)
    (hl : ∀ i, P i → i < d → ρ i < dr) : Good (widen ρ P d dr) d (dr + d) where
  inj {i j} h := by
    unfold widen at h
    split at h <;> split at h
    · next h1 h2 => exact ha h1.1 h2.1 h
    · next h1 h2 => have := hl i h1.1 h1.2; omega
    · next h1 h2 => have := hl j h2.1 h2.2; omega
    · omega
  low {i} hi := by
    unfold widen
    split
    · next h => have := hl i h.1 h.2; omega
    · omega
  top k := by
    unfold widen
    rw [if_neg (fun h => by omega)]; omega

theorem ren_widen {ρ : Nat → Nat} {P : Nat → Prop} {d dr : Nat} {e : Expr}
    (hP : ∀ i, Occ e i → P i) (hw : WScoped d e) : ren (widen ρ P d dr) e = ren ρ e :=
  ren_congr fun l hl => by
    have h1 : P l.1 := hP _ ⟨l, hl, rfl⟩
    have h2 : l.1 < d := (WScoped_leaves e hw l hl).1
    simp only [widen, h1, h2, and_self, if_true]

theorem occ_low {ρ : Nat → Nat} {dr : Nat} {e : Expr} (h : WScoped dr (ren ρ e)) :
    ∀ i, Occ e i → ρ i < dr := by
  rintro i ⟨l, hl, rfl⟩
  exact (WScoped_leaves _ h (renLeaf ρ l) (by
    rw [fvarLeaves_ren]; exact List.mem_map_of_mem hl)).1

section One
variable {ρ : Nat → Nat} {d dr : Nat} {e : Expr}

/-- The step from `widen ρ` at the deeper depth to `ρ` itself, for every slot that gives a term. -/
theorem slot_ren {f : Nat → Expr → CheckM Expr} (hf : ExprRen f)
    (hs : ∀ {e'}, f d e = .ok e' → WScoped d e')
    (ho : ∀ {e'}, f d e = .ok e' → ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves)
    (hd : f (dr + d) (ren ρ e) = f dr (ren ρ e))
    (ha : Apart ρ (Occ e)) (hw : WScoped d e) (hwr : WScoped dr (ren ρ e)) :
    f dr (ren ρ e) = (f d e).map (ren ρ) := by
  have hg : Good (widen ρ (Occ e) d dr) d (dr + d) :=
    widen_good ha fun i hi _ => occ_low hwr i hi
  have he : ren (widen ρ (Occ e) d dr) e = ren ρ e := ren_widen (fun _ h => h) hw
  have h := hf hg (e := e) ⟨hw, by rw [he]; exact hwr.mono (Nat.le_add_right dr d)⟩
  rw [he, hd] at h
  rw [h]
  cases hr : f d e with
  | error err => rfl
  | ok e' =>
    show Except.ok _ = Except.ok _
    rw [ren_widen (fun i hi => by
      obtain ⟨l, hl, rfl⟩ := hi; exact ⟨l, ho hr l hl, rfl⟩) (hs hr)]

theorem depth_up {e : Expr} (h : WScoped dr e) : e.wscopedB (dr + d) = true :=
  (h.mono (Nat.le_add_right dr d)).to_wscopedB

/-- **Head normalization under other numbers.** -/
theorem whnfCore_ren (henv : EnvWF env) {c : Bool} (ha : Apart ρ (Occ e))
    (hw : WScoped d e) (hwr : WScoped dr (ren ρ e)) :
    whnfCore mode eager env dr (ren ρ e) c = (whnfCore mode eager env d e c).map (ren ρ) :=
  slot_ren (f := fun d e => whnfCore mode eager env d e c)
    (fun hg _ hs => (renClaims henv eager).whnfCore hg hs)
    (fun h => whnfCore_WScoped henv h hw) (fun h => ((scopedIn_knot henv).1 c h (i := (· ∈ e.fvarLeaves)) ⟨hw, fun _ hl => hl⟩).2)
    (whnfCore_depth_inv henv (depth_up hwr) hwr.to_wscopedB) ha hw hwr

/-- **The reduction loop under other numbers.** -/
theorem whnf_ren (henv : EnvWF env) (ha : Apart ρ (Occ e))
    (hw : WScoped d e) (hwr : WScoped dr (ren ρ e)) :
    whnf mode eager env dr (ren ρ e) = (whnf mode eager env d e).map (ren ρ) :=
  slot_ren (f := whnf mode eager env)
    (renClaims henv eager).whnf
    (fun h => whnf_WScoped henv h hw) (fun h => whnf_fvarLeaves henv h)
    (whnf_depth_inv henv (depth_up hwr) hwr.to_wscopedB) ha hw hwr

/-- **Inference with checks under other numbers.** -/
theorem inferTypeCore_ren (henv : EnvWF env) (ha : Apart ρ (Occ e))
    (hw : WScoped d e) (hwr : WScoped dr (ren ρ e)) :
    inferTypeCore mode eager env dr (ren ρ e) =
      (inferTypeCore mode eager env d e).map (ren ρ) :=
  slot_ren (f := inferTypeCore mode eager env)
    (renClaims henv eager).infer
    (fun h => inferTypeCore_WScoped henv h hw) (fun h => inferTypeCore_fvarLeaves henv h hw)
    (inferTypeCore_depth_inv henv (depth_up hwr) hwr.to_wscopedB) ha hw hwr

/-- **Inference without checks under other numbers.** -/
theorem inferTypeIO_ren (henv : EnvWF env) (ha : Apart ρ (Occ e))
    (hw : WScoped d e) (hwr : WScoped dr (ren ρ e)) :
    inferTypeIO mode eager env dr (ren ρ e) = (inferTypeIO mode eager env d e).map (ren ρ) :=
  slot_ren (f := inferTypeIO mode eager env)
    (renClaims henv eager).inferIO
    (fun h => inferTypeIO_WScoped henv h hw) 
    (fun h => ((scopedIn_knot henv).2.2.2 h (i := (· ∈ e.fvarLeaves)) ⟨hw, fun _ hl => hl⟩).2)
    (inferTypeIO_depth_inv henv (depth_up hwr) hwr.to_wscopedB) ha hw hwr

/-- **Definitional equality under other numbers**: one renaming for both sides, one to one on the
variables of both together. -/
theorem isDefEqCore_ren (henv : EnvWF env) {a b : Expr}
    (ha : Apart ρ (fun i => Occ a i ∨ Occ b i))
    (hwa : WScoped d a) (hwb : WScoped d b)
    (hwar : WScoped dr (ren ρ a)) (hwbr : WScoped dr (ren ρ b)) :
    isDefEqCore mode eager env dr (ren ρ a) (ren ρ b) = isDefEqCore mode eager env d a b := by
  have hg : Good (widen ρ (fun i => Occ a i ∨ Occ b i) d dr) d (dr + d) :=
    widen_good ha fun i hi _ => hi.elim (occ_low hwar i) (occ_low hwbr i)
  have hea := ren_widen (ρ := ρ) (dr := dr) (P := fun i => Occ a i ∨ Occ b i)
    (fun _ h => Or.inl h) hwa
  have heb := ren_widen (ρ := ρ) (dr := dr) (P := fun i => Occ a i ∨ Occ b i)
    (fun _ h => Or.inr h) hwb
  have h := (renClaims (mode := mode) henv eager).defeq hg (a := a) (b := b)
    ⟨hwa, by rw [hea]; exact hwar.mono (Nat.le_add_right dr d)⟩
    ⟨hwb, by rw [heb]; exact hwbr.mono (Nat.le_add_right dr d)⟩
  rw [hea, heb] at h
  exact (isDefEqCore_depth_inv henv hwar.to_wscopedB hwbr.to_wscopedB (depth_up hwar)
    (depth_up hwbr)).trans h

end One

theorem ren_ren {ρ σ : Nat → Nat} : ∀ (e : Expr), ren σ (ren ρ e) = ren (fun i => σ (ρ i)) e := by
  intro e
  induction e <;> simp_all [ren]

theorem ren_id_on {ρ : Nat → Nat} {e : Expr} (h : ∀ i, Occ e i → ρ i = i) : ren ρ e = e := by
  have h1 : ren ρ e = ren (fun i => i) e := ren_congr fun l hl => h _ ⟨l, hl, rfl⟩
  rw [h1]
  clear h h1
  induction e <;> simp_all [ren]

open Classical in
/-- The way back from the places to the names. -/
noncomputable def back (ρ : Nat → Nat) (P : Nat → Prop) (k : Nat) : Nat :=
  if h : ∃ i, P i ∧ ρ i = k then h.choose else k

theorem back_at {ρ : Nat → Nat} {P : Nat → Prop} (ha : Apart ρ P) {i : Nat} (hi : P i) :
    back ρ P (ρ i) = i := by
  have h : ∃ j, P j ∧ ρ j = ρ i := ⟨i, hi, rfl⟩
  unfold back
  rw [dif_pos h]
  exact ha h.choose_spec.1 hi h.choose_spec.2

theorem occ_ren {ρ : Nat → Nat} {e : Expr} {k : Nat} (h : Occ (ren ρ e) k) :
    ∃ i, Occ e i ∧ ρ i = k := by
  obtain ⟨l, hl, rfl⟩ := h
  rw [fvarLeaves_ren] at hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact ⟨l'.1, ⟨l', hl', rfl⟩, rfl⟩

section Two
variable {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat} {n : Expr}

/-- The renaming that leads from the first context to the second. -/
theorem across (h₁ : Apart ρ₁ (Occ n)) :
    ren (fun k => ρ₂ (back ρ₁ (Occ n) k)) (ren ρ₁ n) = ren ρ₂ n := by
  rw [ren_ren]
  exact ren_congr fun l hl => by rw [back_at h₁ ⟨l, hl, rfl⟩]

theorem across_apart (h₁ : Apart ρ₁ (Occ n)) (h₂ : Apart ρ₂ (Occ n)) :
    Apart (fun k => ρ₂ (back ρ₁ (Occ n) k)) (Occ (ren ρ₁ n)) := by
  intro i j hi hj h
  obtain ⟨i', hi', rfl⟩ := occ_ren hi
  obtain ⟨j', hj', rfl⟩ := occ_ren hj
  simp only [back_at h₁ hi', back_at h₁ hj'] at h
  rw [h₂ hi' hj' h]

/-- One answer with names for both contexts, for a slot that renames and keeps the leaves. -/
theorem slot_two {f : Nat → Expr → CheckM Expr} (h₁ : Apart ρ₁ (Occ n))
    (ho : ∀ {e'}, f d₁ (ren ρ₁ n) = .ok e' → ∀ l ∈ e'.fvarLeaves, l ∈ (ren ρ₁ n).fvarLeaves)
    (hr : f d₂ (ren ρ₂ n) = (f d₁ (ren ρ₁ n)).map (ren fun k => ρ₂ (back ρ₁ (Occ n) k))) :
    ∃ x : CheckM Expr, (∀ t, x = .ok t → ∀ i, Occ t i → Occ n i) ∧
      f d₁ (ren ρ₁ n) = x.map (ren ρ₁) ∧ f d₂ (ren ρ₂ n) = x.map (ren ρ₂) := by
  refine ⟨(f d₁ (ren ρ₁ n)).map (ren (back ρ₁ (Occ n))), ?_, ?_, ?_⟩
  · intro t ht i hi
    cases hx : f d₁ (ren ρ₁ n) with
    | error err => rw [hx] at ht; exact nomatch ht
    | ok e' =>
      rw [hx] at ht
      obtain rfl : ren (back ρ₁ (Occ n)) e' = t := Except.ok.inj ht
      obtain ⟨k, ⟨l, hl, rfl⟩, rfl⟩ := occ_ren hi
      obtain ⟨j, hj, hjk⟩ := occ_ren (ρ := ρ₁) (e := n) ⟨l, ho hx l hl, rfl⟩
      rw [← hjk, back_at h₁ hj]; exact hj
  · cases hx : f d₁ (ren ρ₁ n) with
    | error err => rfl
    | ok e' =>
      show Except.ok _ = Except.ok _
      rw [ren_ren, ren_id_on]
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨j, hj, hjk⟩ := occ_ren (ρ := ρ₁) (e := n) ⟨l, ho hx l hl, rfl⟩
      rw [← hjk, back_at h₁ hj]
  · rw [hr]
    cases hx : f d₁ (ren ρ₁ n) with
    | error err => rfl
    | ok e' =>
      show Except.ok _ = Except.ok _
      rw [ren_ren]

/-- **A kept type is con-leche's type in every context that gives its names different places.** -/
theorem inferTypeCore_two (henv : EnvWF env) (h₁ : Apart ρ₁ (Occ n)) (h₂ : Apart ρ₂ (Occ n))
    (hw₁ : WScoped d₁ (ren ρ₁ n)) (hw₂ : WScoped d₂ (ren ρ₂ n)) :
    ∃ x : CheckM Expr, (∀ t, x = .ok t → ∀ i, Occ t i → Occ n i) ∧
      inferTypeCore mode eager env d₁ (ren ρ₁ n) = x.map (ren ρ₁) ∧
      inferTypeCore mode eager env d₂ (ren ρ₂ n) = x.map (ren ρ₂) :=
  slot_two (f := inferTypeCore mode eager env) h₁ (fun h => inferTypeCore_fvarLeaves henv h hw₁) (by
    have h := inferTypeCore_ren (mode := mode) (eager := eager) (dr := d₂) henv
      (across_apart h₁ h₂) hw₁ (by rw [across h₁]; exact hw₂)
    rwa [across h₁] at h)

theorem inferTypeIO_two (henv : EnvWF env) (h₁ : Apart ρ₁ (Occ n)) (h₂ : Apart ρ₂ (Occ n))
    (hw₁ : WScoped d₁ (ren ρ₁ n)) (hw₂ : WScoped d₂ (ren ρ₂ n)) :
    ∃ x : CheckM Expr, (∀ t, x = .ok t → ∀ i, Occ t i → Occ n i) ∧
      inferTypeIO mode eager env d₁ (ren ρ₁ n) = x.map (ren ρ₁) ∧
      inferTypeIO mode eager env d₂ (ren ρ₂ n) = x.map (ren ρ₂) :=
  slot_two (f := inferTypeIO mode eager env) h₁
    (fun h => ((scopedIn_knot henv).2.2.2 h (i := (· ∈ (ren ρ₁ n).fvarLeaves))
      ⟨hw₁, fun _ hl => hl⟩).2) (by
    have h := inferTypeIO_ren (mode := mode) (eager := eager) (dr := d₂) henv
      (across_apart h₁ h₂) hw₁ (by rw [across h₁]; exact hw₂)
    rwa [across h₁] at h)

theorem whnf_two (henv : EnvWF env) (h₁ : Apart ρ₁ (Occ n)) (h₂ : Apart ρ₂ (Occ n))
    (hw₁ : WScoped d₁ (ren ρ₁ n)) (hw₂ : WScoped d₂ (ren ρ₂ n)) :
    ∃ x : CheckM Expr, (∀ t, x = .ok t → ∀ i, Occ t i → Occ n i) ∧
      whnf mode eager env d₁ (ren ρ₁ n) = x.map (ren ρ₁) ∧
      whnf mode eager env d₂ (ren ρ₂ n) = x.map (ren ρ₂) :=
  slot_two (f := whnf mode eager env) h₁ (fun h => whnf_fvarLeaves henv h) (by
    have h := whnf_ren (mode := mode) (eager := eager) (dr := d₂) henv
      (across_apart h₁ h₂) hw₁ (by rw [across h₁]; exact hw₂)
    rwa [across h₁] at h)

theorem whnfCore_two (henv : EnvWF env) {c : Bool} (h₁ : Apart ρ₁ (Occ n))
    (h₂ : Apart ρ₂ (Occ n))
    (hw₁ : WScoped d₁ (ren ρ₁ n)) (hw₂ : WScoped d₂ (ren ρ₂ n)) :
    ∃ x : CheckM Expr, (∀ t, x = .ok t → ∀ i, Occ t i → Occ n i) ∧
      whnfCore mode eager env d₁ (ren ρ₁ n) c = x.map (ren ρ₁) ∧
      whnfCore mode eager env d₂ (ren ρ₂ n) c = x.map (ren ρ₂) :=
  slot_two (f := fun d e => whnfCore mode eager env d e c) h₁
    (fun h => ((scopedIn_knot henv).1 c h (i := (· ∈ (ren ρ₁ n).fvarLeaves))
      ⟨hw₁, fun _ hl => hl⟩).2) (by
    have h := whnfCore_ren (mode := mode) (eager := eager) (dr := d₂) (c := c) henv
      (across_apart h₁ h₂) hw₁ (by rw [across h₁]; exact hw₂)
    rwa [across h₁] at h)

/-- **A kept comparison holds in every context that gives the names of both sides different
places.** -/
theorem isDefEqCore_two (henv : EnvWF env) {a b : Expr}
    (h₁ : Apart ρ₁ (fun i => Occ a i ∨ Occ b i)) (h₂ : Apart ρ₂ (fun i => Occ a i ∨ Occ b i))
    (ha₁ : WScoped d₁ (ren ρ₁ a)) (hb₁ : WScoped d₁ (ren ρ₁ b))
    (ha₂ : WScoped d₂ (ren ρ₂ a)) (hb₂ : WScoped d₂ (ren ρ₂ b)) :
    isDefEqCore mode eager env d₁ (ren ρ₁ a) (ren ρ₁ b) =
      isDefEqCore mode eager env d₂ (ren ρ₂ a) (ren ρ₂ b) := by
  let P : Nat → Prop := fun i => Occ a i ∨ Occ b i
  have hea : ren (fun k => ρ₂ (back ρ₁ P k)) (ren ρ₁ a) = ren ρ₂ a := by
    rw [ren_ren]
    exact ren_congr fun l hl => by rw [back_at h₁ (Or.inl ⟨l, hl, rfl⟩)]
  have heb : ren (fun k => ρ₂ (back ρ₁ P k)) (ren ρ₁ b) = ren ρ₂ b := by
    rw [ren_ren]
    exact ren_congr fun l hl => by rw [back_at h₁ (Or.inr ⟨l, hl, rfl⟩)]
  have h := isDefEqCore_ren (mode := mode) (eager := eager) (dr := d₂) (d := d₁)
    (ρ := fun k => ρ₂ (back ρ₁ P k)) henv (a := ren ρ₁ a) (b := ren ρ₁ b) (by
      intro i j hi hj h
      obtain ⟨i', hi', rfl⟩ : ∃ i', P i' ∧ ρ₁ i' = i := hi.elim
        (fun h => (occ_ren h).imp fun _ h => ⟨Or.inl h.1, h.2⟩)
        (fun h => (occ_ren h).imp fun _ h => ⟨Or.inr h.1, h.2⟩)
      obtain ⟨j', hj', rfl⟩ : ∃ j', P j' ∧ ρ₁ j' = j := hj.elim
        (fun h => (occ_ren h).imp fun _ h => ⟨Or.inl h.1, h.2⟩)
        (fun h => (occ_ren h).imp fun _ h => ⟨Or.inr h.1, h.2⟩)
      have e1 : back ρ₁ P (ρ₁ i') = i' := back_at h₁ hi'
      have e2 : back ρ₁ P (ρ₁ j') = j' := back_at h₁ hj'
      have h' : ρ₂ i' = ρ₂ j' := by rw [← e1, ← e2]; exact h
      rw [h₂ hi' hj' h'])
    ha₁ hb₁ (by rw [hea]; exact ha₂) (by rw [heb]; exact hb₂)
  rw [hea, heb] at h
  exact h.symm

end Two

end ConLecheX86.Names
