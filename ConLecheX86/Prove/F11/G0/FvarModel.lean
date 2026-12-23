import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.M1.LinkHdr

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLeche ConLecheX86.Prove.Store

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.G0.Fvar

open ConLecheX86.Prove.F11

/-- The free-variable range of the term at `h` (M4b `fvarRangeGoSh`'s value, con-leche's `Expr.fvarRange` of the
decode): `idx + 1` at an `fvar` (its annotation not entered), `0` at the other leaves, the `max` of the children at
a compound node. -/
def fvP (st : Store) (h : Handle) : Nat :=
  match st.viewE? h with
  | some (.fvar i _) => i + 1
  | some (.app f a) => if hc : f < h ∧ a < h then max (fvP st f) (fvP st a) else 0
  | some (.lam t b) => if hc : t < h ∧ b < h then max (fvP st t) (fvP st b) else 0
  | some (.forallE t b) => if hc : t < h ∧ b < h then max (fvP st t) (fvP st b) else 0
  | some (.letE t v b) =>
    if hc : t < h ∧ v < h ∧ b < h then max (max (fvP st t) (fvP st v)) (fvP st b) else 0
  | some (.proj _ _ x) => if hc : x < h then fvP st x else 0
  | _ => 0
termination_by h
decreasing_by all_goals first | exact hc | exact hc.1 | exact hc.2.1 | exact hc.2.2 | exact hc.2

/-! ## The unfoldings at a node of a well-formed store -/

open WalkPureAux in
theorem fvP_fvar {st : Store} {h : Handle} {i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    fvP st h = i + 1 := by
  rw [fvP.eq_1, hv]

open WalkPureAux in
theorem fvP_app {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    fvP st h = max (fvP st f) (fvP st a) := by
  have hk := kids hwf hv
  simp only at hk
  rw [fvP.eq_1, hv]; exact dite_eq_left ⟨lt3 hk.1.2, lt3 hk.2.2⟩

open WalkPureAux in
theorem fvP_lam {st : Store} (hwf : st.WF) {h t b : Handle} (hv : st.viewE? h = some (.lam t b)) :
    fvP st h = max (fvP st t) (fvP st b) := by
  have hk := kids hwf hv
  simp only at hk
  rw [fvP.eq_1, hv]; exact dite_eq_left ⟨lt3 hk.1.2, lt3 hk.2.2⟩

open WalkPureAux in
theorem fvP_pi {st : Store} (hwf : st.WF) {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) :
    fvP st h = max (fvP st t) (fvP st b) := by
  have hk := kids hwf hv
  simp only at hk
  rw [fvP.eq_1, hv]; exact dite_eq_left ⟨lt3 hk.1.2, lt3 hk.2.2⟩

open WalkPureAux in
theorem fvP_let {st : Store} (hwf : st.WF) {h t v b : Handle} (hv : st.viewE? h = some (.letE t v b)) :
    fvP st h = max (max (fvP st t) (fvP st v)) (fvP st b) := by
  have hk := kids hwf hv
  simp only at hk
  rw [fvP.eq_1, hv]; exact dite_eq_left ⟨lt3 hk.1.2, lt3 hk.2.1.2, lt3 hk.2.2.2⟩

open WalkPureAux in
theorem fvP_proj {st : Store} (hwf : st.WF) {h sn x : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i x)) :
    fvP st h = fvP st x := by
  have hk := kids hwf hv
  simp only at hk
  rw [fvP.eq_1, hv]; exact dite_eq_left (lt3 hk.2)

/-- The leaves other than `fvar`: `0`. -/
theorem fvP_leaf {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hn : ∀ i ty, v ≠ .fvar i ty) (hn1 : ∀ f a, v ≠ .app f a) (hn2 : ∀ t b, v ≠ .lam t b)
    (hn3 : ∀ t b, v ≠ .forallE t b) (hn4 : ∀ t w b, v ≠ .letE t w b) (hn5 : ∀ sn i x, v ≠ .proj sn i x) :
    fvP st h = 0 := by
  rw [fvP.eq_1, hv]
  cases v <;> simp_all

/-! ## The header bit F_FVAR -/

theorem hasFV_eq (st : Store) (h : Handle) : st.hasFV h = (st.hdrD h).fv := rfl

/-- **The shortcut is value-neutral**: at an expression node of a well-formed store, `fvP st h = 0` iff the header
bit F_FVAR is clear. -/
theorem fvP_zero_iff {st : Store} (hwf : st.WF) :
    ∀ (h : Handle), (st.viewE? h).isSome = true → (fvP st h = 0 ↔ st.hasFV h = false) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hvs
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
  have hk := WalkPureAux.kids hwf hv
  rw [hasFV_eq, ConLecheX86.Link.hdrD_of_viewE hwf hv]
  cases w with
  | fvar i ty =>
    rw [fvP_fvar hv]
    simp [hdrOf]
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
    rw [fvP_app hwf hv]
    have e1 := ih f (WalkPureAux.lt3 hf3) hf
    have e2 := ih a (WalkPureAux.lt3 ha3) ha
    rw [hasFV_eq] at e1 e2
    simp only [hdrOf, Bool.or_eq_false_iff]
    rw [← e1, ← e2]; omega
  | lam f a =>
    obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
    rw [fvP_lam hwf hv]
    have e1 := ih f (WalkPureAux.lt3 hf3) hf
    have e2 := ih a (WalkPureAux.lt3 ha3) ha
    rw [hasFV_eq] at e1 e2
    simp only [hdrOf, Bool.or_eq_false_iff]
    rw [← e1, ← e2]; omega
  | forallE f a =>
    obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
    rw [fvP_pi hwf hv]
    have e1 := ih f (WalkPureAux.lt3 hf3) hf
    have e2 := ih a (WalkPureAux.lt3 ha3) ha
    rw [hasFV_eq] at e1 e2
    simp only [hdrOf, Bool.or_eq_false_iff]
    rw [← e1, ← e2]; omega
  | letE t v b =>
    obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
    rw [fvP_let hwf hv]
    have e1 := ih t (WalkPureAux.lt3 ht3) ht
    have e2 := ih v (WalkPureAux.lt3 hv3) hv'
    have e3 := ih b (WalkPureAux.lt3 hb3) hb
    rw [hasFV_eq] at e1 e2 e3
    simp only [hdrOf, Bool.or_eq_false_iff]
    rw [← e1, ← e2, ← e3]; omega
  | proj sn i x =>
    obtain ⟨hx, hx3⟩ := hk
    rw [fvP_proj hwf hv]
    have e1 := ih x (WalkPureAux.lt3 hx3) hx
    rw [hasFV_eq] at e1
    simp only [hdrOf]
    exact e1
  | bvar _ => rw [fvP.eq_1, hv]; simp [hdrOf]
  | sort _ => rw [fvP.eq_1, hv]; simp [hdrOf]
  | const _ _ => rw [fvP.eq_1, hv]; simp [hdrOf]
  | natLit _ => rw [fvP.eq_1, hv]; simp [hdrOf]
  | strLit _ => rw [fvP.eq_1, hv]; simp [hdrOf]

/-- An fvar node's index is below `2^32` (`Node.fits`). -/
theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h : Handle} {i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have hf := hwf.fits h ent he
  rw [hn] at hf
  simpa [Node.fits] using hf

/-- **The range fits 33 bits**: `fvP st h ≤ 2^32`. -/
theorem fvP_le {st : Store} (hwf : st.WF) : ∀ (h : Handle), fvP st h ≤ 2 ^ 32 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  rw [fvP.eq_1]
  split
  · rename_i i ty hv
    have := fvar_idx_lt hwf hv
    omega
  · split
    · rename_i hc; have := ih _ hc.1; have := ih _ hc.2; omega
    · omega
  · split
    · rename_i hc; have := ih _ hc.1; have := ih _ hc.2; omega
    · omega
  · split
    · rename_i hc; have := ih _ hc.1; have := ih _ hc.2; omega
    · omega
  · split
    · rename_i hc; have := ih _ hc.1; have := ih _ hc.2.1; have := ih _ hc.2.2; omega
    · omega
  · split
    · rename_i hc; exact ih _ hc
    · omega
  · omega

/-! ## The model's run -/

variable {σ : Type} [IndCtx σ]

open WalkPureAux in
theorem fvarGo_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle)
    (m : Std.HashMap Handle Nat), ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    Memo (fvP (IndCtx.store s)) m →
    ∃ m', Memo (fvP (IndCtx.store s)) m' ∧
      (fvarRangeGoSh (σ := σ) m fuel h).run s = .ok ((fvP (IndCtx.store s) h, m'), s)
  | 0, h, m, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt, hm => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    rw [fvarRangeGoSh.eq_2]
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
    cases hmh : m[h]? with
    | some r =>
      refine ⟨m, hm, ?_⟩
      rw [hm _ _ hmh]; rfl
    | none =>
      simp only [StateT.run_bind, view_run hv, ok_bind]
      cases w with
      | fvar i ty =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok, fvP_fvar hv]
      | app f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := fvarGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := fvarGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, fvP_app hwf hv]
      | lam f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := fvarGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := fvarGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, fvP_lam hwf hv]
      | forallE f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := fvarGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := fvarGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, fvP_pi hwf hv]
      | letE t v b =>
        obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := fvarGo_run hwf fuel t m ht (fl ht3) hm
        obtain ⟨m2, hm2, r2⟩ := fvarGo_run hwf fuel v m1 hv' (fl hv3) hm1
        obtain ⟨m3, hm3, r3⟩ := fvarGo_run hwf fuel b m2 hb (fl hb3) hm2
        refine ⟨_, hm3.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, r3, ok_bind, StateT.run_pure, pure_ok, fvP_let hwf hv]
      | proj sn i x =>
        obtain ⟨hx, hx3⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := fvarGo_run hwf fuel x m hx (fl hx3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, fvP_proj hwf hv]
      | bvar _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok, fvP_leaf hv
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      | sort _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok, fvP_leaf hv
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      | const _ _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok, fvP_leaf hv
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      | natLit _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok, fvP_leaf hv
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      | strLit _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok, fvP_leaf hv
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]

/-- **`fvarB` (M4b) is the memo-free `fvP`**, its state unchanged: total for every expression node below `2^32` of
a well-formed store. -/
theorem fvarB_run {s : σ} (hwf : (IndCtx.store s).WF) {e : Handle} (he : ((IndCtx.store s).viewE? e).isSome)
    (h32 : e < 2 ^ 32) : (fvarB (σ := σ) coreWalkFuel e) s = .ok (fvP (IndCtx.store s) e, s) := by
  obtain ⟨m', -, r⟩ := fvarGo_run (σ := σ) hwf coreWalkFuel e ∅ he
    (WalkPureAux.lt_fuel h32) (WalkPureAux.memo_empty _)
  show ((fvarRangeGoSh ∅ coreWalkFuel e : AM σ _) >>= fun p => pure p.1).run s = _
  simp only [StateT.run_bind, r, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]

end ConLecheX86.Prove.F11.G0.Fvar
