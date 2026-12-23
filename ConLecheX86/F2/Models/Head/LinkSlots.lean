module

public import ConLecheX86.F2.Models.Head.LinkRel

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

variable {env : Env} {d : Nat} {st st' : Store} {A A' : Area} {lo bt hi : Nat}

/-- The slot that a variable has is in the area; so an environment with a value has its top there. -/
theorem EnvR.top {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {e : Nat} {V : List Expr} (h : EnvR Gd Lv st A lo bt hi e V)
    (hV : V ≠ []) : e ≤ Area.nSlots ∧ V.length + lo ≤ e := by
  refine ⟨?_, h.length_le hV⟩
  cases h with
  | nil => exact absurd rfl hV
  | @cons _ _ e1 _ _ he _ hs _ =>
    have : e1 < Area.nSlots := by cases hs <;> assumption
    omega

theorem Area.Copied.keep {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {i j n : Nat} (hc : Area.Copied A A' i j n) (hl : i + n ≤ lo) :
    Keep Gd Lv st A lo (fun _ => False) st A' :=
  Keep.slots hc.rc hc.nx fun k hk hj => by
    have : i + n ≤ k := by rcases hj with h | h; omega; exact h.elim
    exact ⟨hc.hOut k hk (.inr this), hc.pOut k hk (.inr this)⟩

theorem copyEnv (hw : A.Wf) {e c n : Nat} {V : List Expr} (h : EnvR (GdL d) (LvE env) st A lo bt hi e V) (hn : n ≤ V.length) (hc : n ≤ c) (hcl : c ≤ lo)
    (hin : c ≤ Area.nSlots) (bt' : Nat) :
    EnvR (GdL d) (LvE env) st (A.copyDown c e n) (c - n) bt hi c (V.take n) ∧ Kp env d st A c bt' st (A.copyDown c e n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp only [List.take_zero]
    exact ⟨.nil, Kp.refl hw _ _⟩
  · have hV : V ≠ [] := by intro h0; rw [h0] at hn; simp at hn; omega
    obtain ⟨h1, h2⟩ := h.top hV
    have hR := relOK_link env d
    have hcop : Area.Copied A (A.copyDown c e n) (c - n) (e - n) n := by
      have := Area.copied_down n hw (i := c - n) (j := e - n) (by omega) (by omega) (by omega)
      rwa [show c - n + n = c by omega, show e - n + n = e by omega] at this
    have k : Kp env d st A c bt' st (A.copyDown c e n) := Kp.copied hcop (by omega) bt'
    refine ⟨EnvR.of_slots _ (by rw [List.length_take]; omega) (fun j hj => ?_), k⟩
    rw [List.length_take] at hj
    rw [List.getElem_take]
    have hs := (h.get (j := j) (List.getElem?_eq_getElem (by omega))).2.2
    refine (SlotR.at hR.inst hR.ext (hcop.keep (lo := lo) (by omega)) (by omega) ?_ (fun _ => ?_) hs).mono (by omega)
    · have := hcop.h (n - 1 - j) (by omega)
      rwa [show c - n + (n - 1 - j) = c - 1 - j by omega, show e - n + (n - 1 - j) = e - 1 - j by omega] at this
    · have := hcop.p (n - 1 - j) (by omega)
      rwa [show c - n + (n - 1 - j) = c - 1 - j by omega, show e - n + (n - 1 - j) = e - 1 - j by omega] at this

theorem copyArgs (hw : A.Wf) {sb a b : Nat} {Xs : List Expr} (h : ArgsR (GdL d) (LvE env) st A lo bt hi sb a Xs) (hsb : sb ≤ Area.nSlots) (hb : b ≤ a)
    (hr : sb - a ≤ b) (hl : b ≤ lo) (bt' : Nat) :
    ArgsR (GdL d) (LvE env) st (A.copyDown b sb (sb - a)) lo bt hi b (b - (sb - a)) Xs ∧ Kp env d st A b bt' st (A.copyDown b sb (sb - a)) := by
  obtain ⟨h1, h2⟩ := h.slots
  have hR := relOK_link env d
  have hcop : Area.Copied A (A.copyDown b sb (sb - a)) (b - (sb - a)) a (sb - a) := by
    have := Area.copied_down (sb - a) hw (i := b - (sb - a)) (j := a) (by omega) (by omega) (by omega)
    rwa [show b - (sb - a) + (sb - a) = b by omega, show a + (sb - a) = sb by omega] at this
  have k : Kp env d st A b bt' st (A.copyDown b sb (sb - a)) := Kp.copied hcop (by omega) bt'
  refine ⟨ArgsR.of_slots Xs (by omega) (fun j hj => ?_), k⟩
  exact SlotR.at hR.inst hR.ext (hcop.keep (lo := lo) (by omega)) (by omega) (hcop.h j (by omega)) (fun _ => hcop.p j (by omega)) (h2 j hj)

/-- **Arguments taken as the first values of the environment below them**, the last one first. -/
theorem turnArgs {sb a c : Nat} {as Xs V : List Expr} (h : ArgsR (GdL d) (LvE env) st A lo bt hi sb a (as ++ Xs)) (hV : EnvR (GdL d) (LvE env) st A c bt hi a V)
    (hc : c + V.length ≤ a) (hl : c ≤ lo) :
    EnvR (GdL d) (LvE env) st A c bt hi (a + as.length) (as.reverse ++ V) ∧ ArgsR (GdL d) (LvE env) st A lo bt hi sb (a + as.length) Xs := by
  obtain ⟨h1, h2⟩ := h.slots
  rw [List.length_append] at h1
  constructor
  · refine EnvR.of_slots _ (by rw [List.length_append, List.length_reverse]; omega) (fun j hj => ?_)
    rw [List.length_append, List.length_reverse] at hj
    by_cases hja : j < as.length
    · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hja), List.getElem_reverse]
      have := h2 (as.length - 1 - j) (by rw [List.length_append]; omega)
      rw [List.getElem_append_left (by omega)] at this
      rw [show a + as.length - 1 - j = a + (as.length - 1 - j) by omega]
      exact this.mono hl
    · rw [List.getElem_append_right (by rw [List.length_reverse]; omega)]
      have := (hV.get (j := j - as.length) (List.getElem?_eq_getElem (by omega))).2.2
      rw [show a + as.length - 1 - j = a - 1 - (j - as.length) by omega]
      simp only [List.length_reverse]
      exact this
  · refine ArgsR.of_slots Xs (by omega) (fun j hj => ?_)
    have := h2 (as.length + j) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
    simp only [Nat.add_sub_cancel_left] at this
    rwa [Nat.add_assoc]

/-! ## One slot -/

theorem dec_lt {st : Store} (hwf : st.WF) {h : Handle} {X : Expr} (hd : st.decodeE h = some X) : h < 2 ^ 32 := (dec_bounds hwf hd).2

/-- A closed term's node in the slot. -/
theorem pushNode (hwf : st.WF) (hw : A.Wf) {i x : Nat} {X : Expr} (hin : i < Area.nSlots) (hd : st.decodeE x = some X) (hg : GdL d 0 X) (bt' : Nat) :
    SlotR (GdL d) (LvE env) st (A.setH i x) lo bt hi i X ∧ Kp env d st A (i + 1) bt' st (A.setH i x) := by
  obtain ⟨h0, h1⟩ := dec_bounds hwf hd
  have e : (A.setH i x).h i = x := by rw [Area.h_setH hw hin h1, ite_eq_left rfl]
  exact ⟨.node hin (by rw [e]; exact h0) (by rw [e]; exact hd) hg, Kp.setH hw (Nat.lt_succ_self _) hin h1 _⟩

theorem pushVar (hw : A.Wf) {i j : Nat} {X : Expr} (hin : i < Area.nSlots) (hs : SlotR (GdL d) (LvE env) st A lo bt hi j X) (hl : i < lo) (bt' : Nat) :
    SlotR (GdL d) (LvE env) st (A.copy i j) lo bt hi i X ∧ Kp env d st A (i + 1) bt' st (A.copy i j) := by
  have hR := relOK_link env d
  have hj : j < Area.nSlots := by cases hs <;> assumption
  have k : Kp env d st A (i + 1) bt' st (A.copy i j) := Kp.copy hw (Nat.lt_succ_self _) hin _
  exact ⟨SlotR.at hR.inst hR.ext (show Keep (GdL d) (LvE env) st A lo (fun _ => False) st (A.copy i j) from Keep.slots rfl rfl (fun k hk hj => ⟨by rw [Area.h_copy hw hin hk, ite_eq_right (by rcases hj with h | h; omega; exact h.elim)],
    by rw [Area.p_copy hw hin, ite_eq_right (by rcases hj with h | h; omega; exact h.elim)]⟩)) hin (by rw [Area.h_copy hw hin hin, ite_eq_left rfl]) (fun _ => by rw [Area.p_copy hw hin, ite_eq_left rfl]) hs, k⟩

/-- **A term under the environment as a new record**, its levels still to come from `L`. -/
theorem pushRec (hwf : st.WF) (hw : A.Wf) (hr : A.room = true) {i e : Nat} {x L : Handle} {B B' : Expr} {V : List Expr} (hin : i < Area.nSlots) (hl : i < lo)
    (hd : st.decodeE x = some B) (hs : st.lbr x < satLbr) (hL : LvR st env L B B') (hg : GdL d V.length B')
    (hE : EnvR (GdL d) (LvE env) st A lo bt A.nx e V) (he : Area.off e < 2 ^ 32) (hbt : bt ≤ A.nx) (bt' : Nat) :
    SlotR (GdL d) (LvE env) st ((A.newRec x e L).setRec i A.nx) lo bt (A.nx + 16) i (B'.instantiateList V) ∧
      Kp env d st A (i + 1) bt' st ((A.newRec x e L).setRec i A.nx) := by
  have hR := relOK_link env d
  have hL32 : L < 2 ^ 32 := by
    rcases hL with ⟨rfl, _⟩ | ⟨_, K, us, cv, v, hint, h, _⟩
    · decide
    · exact dec_lt hwf h
  have hx := dec_lt hwf hd
  have hnx : A.nx < 2 ^ 32 := by have := hw.hi; unfold Area.recHi at this; omega
  have w1 := Area.Wf.newRec hw hr x e L
  have hrec := RecR.new hR.inst hR.ext hw hr hx he hL32 hd hs hL hE hg
  have k1 : Kp env d st A (i + 1) bt' st (A.newRec x e L) := Kp.newRec hw hr hx he hL32 _ _
  have k2 : Kp env d st (A.newRec x e L) (i + 1) bt' st ((A.newRec x e L).setH i 0) := Kp.setH w1 (Nat.lt_succ_self _) hin (by omega) _
  have w2 := w1.setH i 0
  have k3 : Kp env d st ((A.newRec x e L).setH i 0) (i + 1) bt' st ((A.newRec x e L).setRec i A.nx) :=
    Kp.slots (A := (A.newRec x e L).setH i 0) (b := i + 1) (w2.setP i _) rfl rfl
      (fun k hk (hj : i + 1 ≤ k) => ⟨Area.h_setP hk, by rw [Area.p_setP w2 hin hnx, ite_eq_right (by omega)]⟩) _
  have k23 := k2.trans k3
  refine ⟨.rcd hin ?_ ?_ ?_ ?_, k1.trans k23⟩
  · show (((A.newRec x e L).setH i 0).setP i A.nx).h i = 0
    rw [Area.h_setP hin, Area.h_setH w1 hin (by omega), ite_eq_left rfl]
  · show bt ≤ (((A.newRec x e L).setH i 0).setP i A.nx).p i
    rw [Area.p_setP w2 hin hnx, ite_eq_left rfl]; exact hbt
  · show (((A.newRec x e L).setH i 0).setP i A.nx).p i < A.nx + 16
    rw [Area.p_setP w2 hin hnx, ite_eq_left rfl]; omega
  · show RecR _ _ st _ lo bt ((((A.newRec x e L).setH i 0).setP i A.nx).p i) _
    rw [Area.p_setP w2 hin hnx, ite_eq_left rfl]
    refine hrec.keep hR.inst hR.ext (show Keep (GdL d) (LvE env) st (A.newRec x e L) lo (fun _ => False) st ((A.newRec x e L).setRec i A.nx) from
      Keep.slots rfl rfl (fun k hk hj => ?_))
    have hj' : ¬ i = k := by rcases hj with h | h; omega; exact h.elim
    show (((A.newRec x e L).setH i 0).setP i A.nx).h k = _ ∧ (((A.newRec x e L).setH i 0).setP i A.nx).p k = _
    exact ⟨by rw [Area.h_setP hk, Area.h_setH w1 hin (by omega), ite_eq_right hj'], by rw [Area.p_setP w2 hin hnx, ite_eq_right hj', Area.p_setH hin]⟩

/-! ## The state behind a push -/

/-- A term with its levels: the parts. -/
theorem LvR.app {L : Handle} {F B T' : Expr} (h : LvR st env L (.app F B) T') : ∃ F' B', T' = .app F' B' ∧ LvR st env L F F' ∧ LvR st env L B B' := by
  rcases h with ⟨h0, rfl⟩ | ⟨h0, K, us, cv, v, hint, h1, h2, h3, rfl⟩
  · exact ⟨F, B, rfl, .inl ⟨h0, rfl⟩, .inl ⟨h0, rfl⟩⟩
  · exact ⟨_, _, by simp only [Expr.instantiateLevelParams], .inr ⟨h0, K, us, cv, v, hint, h1, h2, h3, rfl⟩, .inr ⟨h0, K, us, cv, v, hint, h1, h2, h3, rfl⟩⟩

theorem LvR.lam {L : Handle} {t b T' : Expr} (h : LvR st env L (.lam t b) T') : ∃ t' b', T' = .lam t' b' ∧ LvR st env L b b' := by
  rcases h with ⟨h0, rfl⟩ | ⟨h0, K, us, cv, v, hint, h1, h2, h3, rfl⟩
  · exact ⟨t, b, rfl, .inl ⟨h0, rfl⟩⟩
  · exact ⟨t.instantiateLevelParams cv.levelParams us, _, by simp only [Expr.instantiateLevelParams], .inr ⟨h0, K, us, cv, v, hint, h1, h2, h3, rfl⟩⟩

theorem LvR.letE {L : Handle} {t v b T' : Expr} (h : LvR st env L (.letE t v b) T') :
    ∃ t' v' b', T' = .letE t' v' b' ∧ LvR st env L v v' ∧ LvR st env L b b' := by
  rcases h with ⟨h0, rfl⟩ | ⟨h0, K, us, cv, w, hint, h1, h2, h3, rfl⟩
  · exact ⟨t, v, b, rfl, .inl ⟨h0, rfl⟩, .inl ⟨h0, rfl⟩⟩
  · exact ⟨t.instantiateLevelParams cv.levelParams us, _, _, by simp only [Expr.instantiateLevelParams], .inr ⟨h0, K, us, cv, w, hint, h1, h2, h3, rfl⟩, .inr ⟨h0, K, us, cv, w, hint, h1, h2, h3, rfl⟩⟩

theorem LvR.bvar {L : Handle} {j : Nat} {T' : Expr} (h : LvR st env L (.bvar j) T') : T' = .bvar j := by
  rcases h with ⟨h0, rfl⟩ | ⟨h0, K, us, cv, w, hint, h1, h2, h3, rfl⟩
  · rfl
  · simp only [Expr.instantiateLevelParams]

/-- **The head's argument is in the slot below**, the function part is the head. -/
theorem HeadAt.push {s : MS} {f L : Handle} {F F' B' : Expr} {V As : List Expr} (hlo : s.a ≤ s.sb) (ha : s.a ≠ 0)
    (hf : st.decodeE f = some F) (hfs : st.lbr f < satLbr) (hF : LvR st env L F F') (hg : GdL d V.length F')
    (hE : EnvR (GdL d) (LvE env) st s.A s.sb (placeLo s.mode) s.A.nx s.e V)
    (hA : ArgsR (GdL d) (LvE env) st s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a As) (k : Kp env d st s.A s.a (placeLo s.mode) st' A')
    (hs : SlotR (GdL d) (LvE env) st' A' s.sb (placeLo s.mode) A'.nx (s.a - 1) (B'.instantiateList V)) :
    HeadAt env d st' s.sb L { s with A := A', a := s.a - 1, t := f } (TState.term ⟨.app F' B', V, As⟩) := by
  have hR := relOK_link env d
  have hx := k.ext
  refine ⟨F, ⟨F', V, B'.instantiateList V :: As⟩, decodeE_ext hx hf, by rw [lbr_ext hx hf]; exact hfs, hF.ext hx, hg,
    (k.envs hlo hE).monoHi k.nx, .cons (by show s.a - 1 < s.sb; omega) hs ?_, (TState.term_app F' B' V As).symm⟩
  have := (k.args hlo (Nat.le_refl _) hA).monoHi k.nx
  rwa [show s.a - 1 + 1 = s.a by omega]

end ConLecheX86.Link.Head
