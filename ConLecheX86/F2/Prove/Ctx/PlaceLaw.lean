import ConLecheX86.F2.Prove.Ctx.PlaceTab
import ConLecheX86.M3a.AbstractLink

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx

/-- What an answer `q` for the term `e` says. -/
def Part (st : Store) (opened : List Handle) (e q : Nat) : Prop := q < opened.length → Stands st opened e q

theorem Stands.mono {st : Store} {l : List Handle} {e q q' : Nat} (h : Stands st l e q) (hq : q ≤ q') : Stands st l e q' :=
  ⟨h.live, fun w hw => (h.at_ w hw).imp (fun ⟨p, h1, h2⟩ => ⟨p, Nat.le_trans h1 hq, h2⟩) id⟩

theorem Part.mono {st : Store} {l : List Handle} {e q q' : Nat} (h : Part st l e q) (hq : q ≤ q') : Part st l e q' :=
  fun h' => (h (Nat.lt_of_le_of_lt hq h')).mono hq

/-- A term that has a variable shows it in its header. -/
theorem VarOf.hasFvar {st : Store} (hwf : st.WF) {w e : Handle} (h : VarOf st w e) : ∀ E, st.decodeE e = some E → E.hasFvar = true := by
  have two : ∀ {f : Expr → Expr → Expr} {a b : Option Expr} {E : Expr}, opt2 f a b = some E → ∃ A B, a = some A ∧ b = some B ∧ E = f A B := by
    intro f a b E h
    cases a <;> cases b <;> simp_all [opt2]
  have three : ∀ {f : Expr → Expr → Expr → Expr} {a b c : Option Expr} {E : Expr}, opt3 f a b c = some E → ∃ A B C, a = some A ∧ b = some B ∧ c = some C ∧ E = f A B C := by
    intro f a b c E h
    cases a <;> cases b <;> cases c <;> simp_all [opt3]
  induction h with
  | here hv =>
    intro E hE
    rw [decodeE_of_view hwf hv] at hE
    simp only [Option.map_eq_some_iff] at hE
    obtain ⟨a, -, rfl⟩ := hE
    rfl
  | appF hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, h1, h2, rfl⟩ := two hE; simp [Expr.hasFvar, ih _ h1]
  | appA hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, h1, h2, rfl⟩ := two hE; simp [Expr.hasFvar, ih _ h2]
  | lamT hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, h1, h2, rfl⟩ := two hE; simp [Expr.hasFvar, ih _ h1]
  | lamB hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, h1, h2, rfl⟩ := two hE; simp [Expr.hasFvar, ih _ h2]
  | piT hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, h1, h2, rfl⟩ := two hE; simp [Expr.hasFvar, ih _ h1]
  | piB hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, h1, h2, rfl⟩ := two hE; simp [Expr.hasFvar, ih _ h2]
  | letT hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, C, h1, h2, h3, rfl⟩ := three hE; simp [Expr.hasFvar, ih _ h1]
  | letV hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, C, h1, h2, h3, rfl⟩ := three hE; simp [Expr.hasFvar, ih _ h2]
  | letB hv _ ih => intro E hE; rw [decodeE_of_view hwf hv] at hE; obtain ⟨A, B, C, h1, h2, h3, rfl⟩ := three hE; simp [Expr.hasFvar, ih _ h3]
  | @proj _ s x _ hv _ ih =>
    intro E hE
    rw [decodeE_of_view hwf hv] at hE
    simp only at hE
    cases hx : st.decodeE x with
    | none => rw [hx] at hE; cases hs : st.decodeN s <;> rw [hs] at hE <;> cases hE
    | some X =>
      rw [hx] at hE
      cases hs : st.decodeN s with
      | none => rw [hs] at hE; cases hE
      | some N => rw [hs] at hE; cases hE; simp [Expr.hasFvar, ih _ hx]

/-- **A term without variables.** -/
theorem Part.of_cut {st : Store} (hwf : st.WF) {l : List Handle} {e : Handle} (hd : (st.decodeE e).isSome) (hc : fvCut st e = true) (q : Nat) : Part st l e q := by
  intro _
  refine ⟨hd, fun w hw => ?_⟩
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have h1 := hw.hasFvar hwf E hE
  rw [fvCut_hasFvar hwf hE hc] at h1
  cases h1

section Nodes

variable {st : Store} {l : List Handle} {q : Nat}

theorem Part.app (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : Part st l f q) (ha : Part st l a q) : Part st l h q := by
  intro hq
  refine ⟨ConLecheX86.Prove.Walk.decodeE_isSome_view hwf hv, fun w hw => ?_⟩
  cases hw with
  | appF hv' hw => rw [hv] at hv'; cases hv'; exact (hf hq).at_ w hw
  | appA hv' hw => rw [hv] at hv'; cases hv'; exact (ha hq).at_ w hw
  | _ hv' => rw [hv] at hv'; cases hv'

theorem Part.lam (hwf : st.WF) {h t b : Handle} (hv : st.viewE? h = some (.lam t b)) (ht : Part st l t q) (hb : Part st l b q) : Part st l h q := by
  intro hq
  refine ⟨ConLecheX86.Prove.Walk.decodeE_isSome_view hwf hv, fun w hw => ?_⟩
  cases hw with
  | lamT hv' hw => rw [hv] at hv'; cases hv'; exact (ht hq).at_ w hw
  | lamB hv' hw => rw [hv] at hv'; cases hv'; exact (hb hq).at_ w hw
  | _ hv' => rw [hv] at hv'; cases hv'

theorem Part.pi (hwf : st.WF) {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) (ht : Part st l t q) (hb : Part st l b q) : Part st l h q := by
  intro hq
  refine ⟨ConLecheX86.Prove.Walk.decodeE_isSome_view hwf hv, fun w hw => ?_⟩
  cases hw with
  | piT hv' hw => rw [hv] at hv'; cases hv'; exact (ht hq).at_ w hw
  | piB hv' hw => rw [hv] at hv'; cases hv'; exact (hb hq).at_ w hw
  | _ hv' => rw [hv] at hv'; cases hv'

theorem Part.letE (hwf : st.WF) {h t v b : Handle} (hv : st.viewE? h = some (.letE t v b)) (ht : Part st l t q) (hx : Part st l v q) (hb : Part st l b q) : Part st l h q := by
  intro hq
  refine ⟨ConLecheX86.Prove.Walk.decodeE_isSome_view hwf hv, fun w hw => ?_⟩
  cases hw with
  | letT hv' hw => rw [hv] at hv'; cases hv'; exact (ht hq).at_ w hw
  | letV hv' hw => rw [hv] at hv'; cases hv'; exact (hx hq).at_ w hw
  | letB hv' hw => rw [hv] at hv'; cases hv'; exact (hb hq).at_ w hw
  | _ hv' => rw [hv] at hv'; cases hv'

theorem Part.proj (hwf : st.WF) {h s e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj s i e)) (he : Part st l e q) : Part st l h q := by
  intro hq
  refine ⟨ConLecheX86.Prove.Walk.decodeE_isSome_view hwf hv, fun w hw => ?_⟩
  cases hw with
  | proj hv' hw => rw [hv] at hv'; cases hv'; exact (he hq).at_ w hw
  | _ hv' => rw [hv] at hv'; cases hv'

/-- A variable is the only variable of itself. -/
theorem VarOf.of_fvar {h w : Handle} {i T : Nat} (hv : st.viewE? h = some (.fvar i T)) (hw : VarOf st w h) : w = h := by
  cases hw with
  | here => rfl
  | _ hv' => rw [hv] at hv'; cases hv'

/-- **A variable at its place.** -/
theorem Part.here (hwf : st.WF) {h : Handle} {i T : Nat} (hv : st.viewE? h = some (.fvar i T)) (hp : l[q]? = some h) : Part st l h q :=
  fun _ => ⟨ConLecheX86.Prove.Walk.decodeE_isSome_view hwf hv, fun w hw => Or.inl ⟨q, Nat.le_refl _, by rw [hw.of_fvar hv]; exact hp⟩⟩

/-- **A variable with a number below the depths without names.** -/
theorem Part.num (hwf : st.WF) {h : Handle} {i T : Nat} (hv : st.viewE? h = some (.fvar i T)) (hi : i < 65536) (q : Nat) : Part st l h q :=
  fun _ => ⟨ConLecheX86.Prove.Walk.decodeE_isSome_view hwf hv, fun w hw => Or.inr ⟨i, T, by rw [hw.of_fvar hv]; exact hv, hi⟩⟩

end Nodes

/-! ## The table -/

section Table

variable {st : Store} {l : List Handle} {ser : BitVec 64} {sers tab : List (BitVec 64)}

theorem getD_set64_at (L : List (BitVec 64)) (i j : Nat) (v : BitVec 64) (h : i < L.length) : (L.set i v).getD j 0#64 = if j = i then v else L.getD j 0#64 := by
  by_cases e : j = i
  · subst e
    rw [if_pos rfl, List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]
  · rw [if_neg e, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getD_eq_getElem?_getD]

/-- **A place that has no number gets the next one.** -/
theorem PlaceTab.number (h : PlaceTab st l ser sers tab) {q : Nat} (hq : q < 65536) (hw : ser.toNat + 1 < 2 ^ 64) :
    PlaceTab st l (ser + 1#64) (sers.set q (ser + 1#64)) tab := by
  have e : (ser + 1#64).toNat = ser.toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hl : q < sers.length := by rw [h.lenS]; exact hq
  refine ⟨by rw [List.length_set]; exact h.lenS, h.lenT, fun p hp => ?_, fun i hi hk => ?_, fun i hi hk hp hn => ?_⟩
  · rw [getD_set64_at _ _ _ _ hl]
    split
    · exact Nat.le_refl _
    · rw [e]; have := h.serLe p hp; omega
  · obtain ⟨h1, h2, h3⟩ := h.slot i hi hk
    exact ⟨h1, h2, by rw [e]; omega⟩
  · rw [getD_set64_at _ _ _ _ hl] at hn
    split at hn
    · obtain ⟨-, -, h3⟩ := h.slot i hi hk
      rw [e] at hn; omega
    · exact h.claim i hi hk hp hn

/-- **A slot is written** with the number that its place has. -/
theorem PlaceTab.put (h : PlaceTab st l ser sers tab) {i e q : Nat} {w : BitVec 64} (hi : i < 65536) (he : e < 2 ^ 32) (hq : q < 65536) (hw : w.toNat = e + q * 2 ^ 32)
    (hn : sers.getD q 0#64 ≠ 0#64) (hp : Part st l e q) : PlaceTab st l ser sers ((tab.set (2 * i) w).set (2 * i + 1) (sers.getD q 0#64)) := by
  have hl := h.lenT
  have g0 : ∀ j, ((tab.set (2 * i) w).set (2 * i + 1) (sers.getD q 0#64)).getD (2 * j) 0#64 = if j = i then w else tab.getD (2 * j) 0#64 := by
    intro j
    rw [getD_set64_at _ _ _ _ (by rw [List.length_set]; omega), if_neg (by omega), getD_set64_at _ _ _ _ (by omega)]
    by_cases e : j = i
    · rw [if_pos (by omega), if_pos e]
    · rw [if_neg (by omega), if_neg e]
  have g1 : ∀ j, ((tab.set (2 * i) w).set (2 * i + 1) (sers.getD q 0#64)).getD (2 * j + 1) 0#64 = if j = i then sers.getD q 0#64 else tab.getD (2 * j + 1) 0#64 := by
    intro j
    rw [getD_set64_at _ _ _ _ (by rw [List.length_set]; omega)]
    by_cases e : j = i
    · rw [if_pos (by omega), if_pos e]
    · rw [if_neg (by omega), if_neg e, getD_set64_at _ _ _ _ (by omega), if_neg (by omega)]
  have k0 : ∀ j, pKey ((tab.set (2 * i) w).set (2 * i + 1) (sers.getD q 0#64)) j = if j = i then e else pKey tab j := by
    intro j; unfold pKey; rw [g0]; split
    · rw [hw]; omega
    · rfl
  have p0 : ∀ j, pPlc ((tab.set (2 * i) w).set (2 * i + 1) (sers.getD q 0#64)) j = if j = i then q else pPlc tab j := by
    intro j; unfold pPlc; rw [g0]; split
    · rw [hw]; omega
    · rfl
  have n0 : ∀ j, pNum ((tab.set (2 * i) w).set (2 * i + 1) (sers.getD q 0#64)) j = if j = i then (sers.getD q 0#64).toNat else pNum tab j := by
    intro j; unfold pNum; rw [g1]; split <;> rfl
  refine ⟨h.lenS, by rw [List.length_set, List.length_set]; exact hl, h.serLe, fun j hj hk => ?_, fun j hj hk hpl hnm => ?_⟩
  · rw [k0] at hk
    rw [p0, n0]
    by_cases e' : j = i
    · rw [if_pos e', if_pos e']
      exact ⟨hq, fun h0 => hn (BitVec.eq_of_toNat_eq h0), h.serLe q hq⟩
    · rw [if_neg e'] at hk ⊢
      rw [if_neg e']
      exact h.slot j hj hk
  · rw [k0] at hk ⊢
    rw [p0] at hpl hnm ⊢
    rw [n0] at hnm
    by_cases e' : j = i
    · rw [if_pos e'] at hpl ⊢
      rw [if_pos e']
      exact hp hpl
    · rw [if_neg e'] at hk hpl hnm ⊢
      rw [if_neg e'] at hnm ⊢
      exact h.claim j hj hk hpl hnm

end Table

end ConLecheX86.F2.Prove.Ctx
