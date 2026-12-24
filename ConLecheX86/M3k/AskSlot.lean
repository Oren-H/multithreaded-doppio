module

public import ConLecheX86.Hand.Link.RoundPair
public import ConLecheX86.M3k.ContextRen
public import ConLecheX86.M2.Facts
import all ConLecheX86.Names.RenDeep

public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link.Kept ConLecheX86.Link.RoundBudget ConLecheX86.Names

/-- **What the loop answers for `E` it answers for `M` within the same budget.** -/
@[expose] def AskSays (P : Env) (d : Nat) (E M : Expr) : Prop :=
  ∀ n w, loopAt .verified false P n d E = .ok w → loopAt .verified false P n d M = .ok w

/-- **A record of the states met before is right.** -/
@[expose] def AskSlotOK (P : Env) (st : Store) (a : AskSlot) : Prop :=
  ∃ G d E C As, (st.withCtx G).decodeE a.e = some E ∧ (st.withCtx G).decodeE a.c = some C ∧ (st.withCtx G).decodeList a.args = some As ∧
    Expr.WScoped d E ∧ Expr.WScoped d (Expr.mkAppN C As) ∧ ResT P E ∧ ResT P (Expr.mkAppN C As) ∧ AskSays P d E (Expr.mkAppN C As)

/-- It is right from any context that is open now. -/
theorem AskSlotOK.here {P : Env} {st : Store} {a : AskSlot} {d : Nat} {E C : Expr} {As : List Expr} (hE : st.decodeE a.e = some E) (hC : st.decodeE a.c = some C)
    (hA : st.decodeList a.args = some As) (hwE : Expr.WScoped d E) (hwM : Expr.WScoped d (Expr.mkAppN C As)) (hrE : ResT P E) (hrM : ResT P (Expr.mkAppN C As))
    (hs : AskSays P d E (Expr.mkAppN C As)) : AskSlotOK P st a := ⟨st.ctx, d, E, C, As, hE, hC, hA, hwE, hwM, hrE, hrM, hs⟩

/-! ## What keeps it -/

theorem askList_mono {f g : Handle → Option Expr} (h : ∀ x e, f x = some e → g x = some e) : ∀ {l : List Handle} {es : List Expr}, l.mapM f = some es → l.mapM g = some es
  | [], es, he => he
  | a :: l, es, he => by
    rw [List.mapM_cons] at he ⊢
    cases hf : f a with
    | none => rw [hf] at he; exact nomatch he
    | some e =>
      cases hl : l.mapM f with
      | none => rw [hf, hl] at he; exact nomatch he
      | some r => rw [hf, hl] at he; rw [h a e hf, askList_mono h hl]; exact he

/-- A store in which every term still stands keeps it. -/
theorem AskSlotOK.of_dec {P : Env} {st st' : Store} (hd : ∀ G h E, (st.withCtx G).decodeE h = some E → (st'.withCtx G).decodeE h = some E) {a : AskSlot}
    (h : AskSlotOK P st a) : AskSlotOK P st' a :=
  let ⟨G, d, E, C, As, h1, h2, h3, h4⟩ := h
  ⟨G, d, E, C, As, hd G _ _ h1, hd G _ _ h2, askList_mono (hd G) h3, h4⟩

/-- A larger store keeps it. -/
theorem AskSlotOK.ext {P : Env} {st st' : Store} (hx : Store.Ext st st') {a : AskSlot} (h : AskSlotOK P st a) : AskSlotOK P st' a :=
  h.of_dec fun G _ _ => decodeE_ext (hx.withCtx G)

/-- It does not read which variables are open. -/
theorem AskSlotOK.withCtx {P : Env} {st : Store} {a : AskSlot} (h : AskSlotOK P st a) (G : List Handle) : AskSlotOK P (st.withCtx G) a := h

theorem AskSays.env {P P' : Env} (hP : EnvExtT P P') {d : Nat} {E M : Expr} (hE : ResT P E) (hM : ResT P M) : AskSays P d E M ↔ AskSays P' d E M := by
  unfold AskSays
  refine forall_congr' fun n => forall_congr' fun w => ?_
  rw [loop_env hP n hE, loop_env hP n hM]

/-- **A later environment keeps it.** -/
theorem AskSlotOK.kept {P P' : Env} (hP : EnvExtT P P') {st : Store} {a : AskSlot} (h : AskSlotOK P st a) : AskSlotOK P' st a :=
  let ⟨G, d, E, C, As, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨G, d, E, C, As, h1, h2, h3, h4, h5, res_ext hP h6, res_ext hP h7, (AskSays.env hP h6 h7).mp h8⟩

/-! ## One term with names, two contexts -/

/-- **The least number of rounds of a term with names is one number**, whatever the names stand for. -/
theorem rounds_two {mode : CheckMode} {eager : Bool} {env : Env} (henv : EnvWF env) {t : Expr} {ρ₁ ρ₂ : Nat → Nat} (h₁ : Apart ρ₁ (Occ t)) (h₂ : Apart ρ₂ (Occ t))
    {d d' : Nat} (hw : Expr.WScoped d (ren ρ₁ t)) (hw' : Expr.WScoped d' (ren ρ₂ t)) {n : Nat} (hr : Rounds mode eager env d (ren ρ₁ t) n) :
    Rounds mode eager env d' (ren ρ₂ t) n := by
  have he : ren (fun k => ρ₂ (back ρ₁ (Occ t) k)) (ren ρ₁ t) = ren ρ₂ t := across h₁
  have hap : Apart (fun k => ρ₂ (back ρ₁ (Occ t) k)) (Occ (ren ρ₁ t)) := across_apart h₁ h₂
  have hwr : Expr.WScoped d' (ren (fun k => ρ₂ (back ρ₁ (Occ t) k)) (ren ρ₁ t)) := by rw [he]; exact hw'
  have hg := widen_good (d := d) (dr := d') hap fun i hi _ => occ_low hwr i hi
  have hrw := ren_widen (dr := d') (P := Occ (ren ρ₁ t)) (ρ := fun k => ρ₂ (back ρ₁ (Occ t) k)) (fun _ h => h) hw
  have hwu : Expr.WScoped (d' + d) (ren ρ₂ t) := hw'.mono (Nat.le_add_right d' d)
  refine rounds_depth henv hwu hw' ((rounds_congr fun m => ?_).mp hr)
  have hl := whnfLoop_ren henv (renClaims (mode := mode) henv eager) m hg (e := ren ρ₁ t) ⟨hw, by rw [hrw, he]; exact hwu⟩
  rw [hrw, he] at hl
  rw [show loopAt mode eager env m (d' + d) (ren ρ₂ t) = _ from hl]; exact ok_map.symm

/-- The application of a node to nodes is one term with names, read in each context. -/
theorem app_names {st : Store} (hwf : st.WF) {c : Handle} {args : List Handle} {G G' : List Handle} {C C' : Expr} {As As' : List Expr}
    (hC : (st.withCtx G).decodeE c = some C) (hA : (st.withCtx G).decodeList args = some As)
    (hC' : (st.withCtx G').decodeE c = some C') (hA' : (st.withCtx G').decodeList args = some As') :
    ∃ t, ren (phi G) t = Expr.mkAppN C As ∧ ren (phi G') t = Expr.mkAppN C' As' := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hC
  obtain ⟨n', hn', rfl⟩ := decodeE_names hwf hC'
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [decodeList_ren hwf] at hA hA'
  obtain ⟨ns, hns, rfl⟩ := Option.map_eq_some_iff.1 hA
  obtain ⟨ns', hns', rfl⟩ := Option.map_eq_some_iff.1 hA'
  obtain rfl := Option.some.inj (hns.symm.trans hns')
  exact ⟨Expr.mkAppN n ns, ren_mkAppN .., ren_mkAppN ..⟩

theorem AskSlotOK.res {P : Env} {st : Store} (hwf : st.WF) {a : AskSlot} (h : AskSlotOK P st a) {C : Expr} {As : List Expr} (hC : st.decodeE a.c = some C)
    (hA : st.decodeList a.args = some As) : ResT P (Expr.mkAppN C As) := by
  obtain ⟨G, d₀, E, C₀, As₀, -, hC₀, hA₀, -, -, -, hrM, -⟩ := h
  obtain ⟨t, ht₀, ht⟩ := app_names (G' := st.ctx) hwf hC₀ hA₀ hC hA
  rw [← ht₀] at hrM
  rw [← ht]
  exact (resolves_ren t).trans ((resolves_ren t).symm.trans hrM)

/-! ## A hit -/

/-- No gap below a number, none below a smaller one. -/
theorem _root_.ConLecheX86.Link.RoundBudget.NoGap.down {mode : CheckMode} {eager : Bool} {env : Env} {W : Nat → Expr → Prop} {n m : Nat} (h : NoGap mode eager env W n)
    (hm : m ≤ n) : NoGap mode eager env W m := fun y h1 h2 => h y h1 (Nat.lt_of_lt_of_le h2 hm)

theorem AskSlotOK.hit {Q : Expr → Prop} {P : Env} (henv : EnvWF P) {st : Store} (hwf : st.WF) {a : AskSlot} (h : AskSlotOK P st a) {v : Handle}
    (hv : ∀ G, ∃ E V, (st.withCtx G).decodeE a.e = some E ∧ (st.withCtx G).decodeE v = some V ∧ ∀ d, Expr.wscopedB d E = true → whnf .verified false P d E = .ok V)
    (hc : ∀ G E, (st.withCtx G).decodeE a.e = some E → Counted Q P false st E)
    {C : Expr} {As : List Expr} (hC : st.decodeE a.c = some C) (hA : st.decodeList a.args = some As) {d : Nat} (hw : Expr.WScoped d (Expr.mkAppN C As)) :
    Counted Q P false st (Expr.mkAppN C As) ∧ ∃ V, st.decodeE v = some V ∧ Expr.WScoped d V ∧ whnf .verified false P d (Expr.mkAppN C As) = .ok V := by
  obtain ⟨G, d₀, E, C₀, As₀, hE, hC₀, hA₀, hwE, hw₀, -, -, hs⟩ := h
  obtain ⟨E', V₀, hE', hV₀, hop⟩ := hv G
  obtain rfl := Option.some.inj (hE.symm.trans hE')
  have hwh : whnf .verified false P d₀ E = .ok V₀ := hop d₀ hwE.to_wscopedB
  have hlE : loopAt .verified false P whnfLoopFuel d₀ E = .ok V₀ := by rw [whnf_unfold] at hwh; exact hwh
  have hlM : loopAt .verified false P whnfLoopFuel d₀ (Expr.mkAppN C₀ As₀) = .ok V₀ := hs _ _ hlE
  obtain ⟨t, ht₀, ht⟩ := app_names (G' := st.ctx) hwf hC₀ hA₀ hC hA
  obtain ⟨m, hm, rfl⟩ := decodeE_names hwf hV₀
  rw [← ht₀] at hlM hw₀
  rw [← ht] at hw ⊢
  have a₀ : Apart (phi G) (Occ t) := phi_apart G _
  have a₁ : Apart (phi st.ctx) (Occ t) := phi_apart _ _
  refine ⟨?_, ren (phi st.ctx) m, ?_, ?_⟩
  · obtain ⟨n, h1, h2⟩ := hc G E hE
    obtain ⟨w, hw1⟩ := (h1 d₀ hwE.to_wscopedB).1
    have h3 := hs n w hw1
    rw [← ht₀] at h3
    obtain ⟨n', hn', hr⟩ := rounds_of_ok h3
    exact ⟨n', fun d' hd' => rounds_two henv a₀ a₁ hw₀ (Expr.WScoped.of_wscopedB hd') hr, h2.down hn'⟩
  · show (st.withCtx st.ctx).decodeE v = _
    rw [decodeE_ren hwf, hm]; rfl
  · obtain ⟨x, -, e1, e2⟩ := whnf_two (mode := .verified) (eager := false) henv a₀ a₁ hw₀ hw
    have hwM : whnf .verified false P d₀ (ren (phi G) t) = .ok (ren (phi G) m) := by rw [whnf_unfold]; exact hlM
    rw [hwM] at e1
    cases x with
    | error err => exact nomatch e1
    | ok u =>
      obtain rfl : m = u := ren_injective (phi_inj G) (Except.ok.inj e1)
      exact ⟨whnf_WScoped henv e2 hw, e2⟩

end ConLecheX86.Link
