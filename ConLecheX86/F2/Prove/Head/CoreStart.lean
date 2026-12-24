import ConLecheX86.F2.Prove.Head.CoreC

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

/-! ## Slots filled from above -/

theorem fillDown_app (A : Area) (n : Nat) (xs ys : List Handle) :
    A.fillDown n (xs ++ ys) = (A.fillDown n xs).fillDown (n - xs.length) ys := by
  induction xs generalizing A n with
  | nil => simp [Area.fillDown]
  | cons x xs ih =>
    simp only [List.cons_append, Area.fillDown, List.length_cons]
    rw [ih, show n - 1 - xs.length = n - (xs.length + 1) by omega]

theorem fillDown_wf {A : Area} (hw : A.Wf) (n : Nat) (xs : List Handle) : (A.fillDown n xs).Wf := by
  induction xs generalizing A n with
  | nil => exact hw
  | cons x xs ih => exact ih (hw.setH _ _) _

/-- What the slots hold. -/
theorem fillDown_h {A : Area} (hw : A.Wf) {xs : List Handle} {n : Nat} (hn : n ≤ Area.nSlots) (hl : xs.length ≤ n) (hx : ∀ x ∈ xs, x < 2 ^ 32) (j : Nat) :
    (A.fillDown n xs).h j = if n - xs.length ≤ j ∧ j < n then xs.getD (n - 1 - j) 0 else A.h j := by
  induction xs generalizing A n with
  | nil =>
    rw [ite_eq_right (by simp only [List.length_nil]; omega)]; rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hl ⊢
    show ((A.setH (n - 1) x).fillDown (n - 1) xs).h j = _
    rw [ih (hw.setH _ _) (by omega) (by omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy)),
      Area.h_setH hw (by omega) (hx x (List.mem_cons_self ..))]
    by_cases h1 : n - 1 - xs.length ≤ j ∧ j < n - 1
    · rw [ite_eq_left h1, ite_eq_left (by omega), show n - 1 - j = (n - 1 - 1 - j) + 1 by omega, List.getD_cons_succ]
    · rw [ite_eq_right h1]
      by_cases h2 : n - 1 = j
      · rw [ite_eq_left h2, ite_eq_left (by omega), show n - 1 - j = 0 by omega, List.getD_cons_zero]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-! ## The environment and the arguments in their slots -/

variable {fe : EnvV} {st : Store}

/-- No node stands at 0. -/
theorem ne_zero_of_dec (hw : st.WF) {h : Handle} (hd : (st.decodeE h).isSome) : h ≠ 0 := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨w, hv⟩ := ConLecheX86.Link.dE_view he
  have hn := ConLecheX86.Link.node?_of_viewE hv
  unfold Store.node? at hn
  obtain ⟨ent, hn, -⟩ := Option.map_eq_some_iff.mp hn
  exact Nat.pos_iff_ne_zero.mp (hw.span h ent hn).1

/-- A closed term's slot. -/
theorem slot_of_clo (hwf : st.WF) {A : Area} {lo bt hi i : Nat} {h : Handle} (hi1 : i < Area.nSlots) (hA : A.h i = h) (hc : Clo st h) :
    ∃ X, SlotR GdS (LvS fe) st A lo bt hi i X := by
  obtain ⟨X, hX, hg⟩ := hc.dec
  refine ⟨X, .node hi1 ?_ (by rw [hA]; exact hX) hg⟩
  rw [hA]
  exact ne_zero_of_dec hwf (by rw [hX]; rfl)

theorem envR_fill (hwf : st.WF) {A : Area} {lo bt hi : Nat} : ∀ (vs : List Handle) (e : Nat), (∀ h ∈ vs, Clo st h) → e ≤ Area.nSlots → lo + vs.length ≤ e →
    (∀ j, j < vs.length → A.h (e - 1 - j) = vs.getD j 0) → ∃ V, V.length = vs.length ∧ EnvR GdS (LvS fe) st A lo bt hi e V
  | [], _, _, _, _, _ => ⟨[], rfl, .nil⟩
  | v :: vs, e, hc, he, hl, hA => by
    simp only [List.length_cons] at hl hA
    obtain ⟨X, hX⟩ := slot_of_clo (fe := fe) (lo := lo) (bt := bt) (hi := hi) hwf (i := e - 1) (by omega)
      (by have := hA 0 (by omega); simpa using this) (hc v (List.mem_cons_self ..))
    obtain ⟨V, hV, hE⟩ := envR_fill (lo := lo) (bt := bt) (hi := hi) hwf vs (e - 1) (fun h hh => hc h (List.mem_cons_of_mem _ hh)) (by omega) (by omega) (fun j hj => by
      have := hA (j + 1) (by omega)
      rw [List.getD_cons_succ] at this
      rw [← this]; congr 1; omega)
    exact ⟨X :: V, by simp [hV], .cons (by omega) (by omega) hX hE⟩

theorem argsR_fill (hwf : st.WF) {A : Area} {lo bt hi sb : Nat} (hs : sb ≤ Area.nSlots) : ∀ (vs : List Handle) (a : Nat), (∀ h ∈ vs, Clo st h) →
    a + vs.length = sb → (∀ j, j < vs.length → A.h (a + j) = vs.getD j 0) → ∃ X, ArgsR GdS (LvS fe) st A lo bt hi sb a X
  | [], a, _, hl, _ => ⟨[], by simp only [List.length_nil, Nat.add_zero] at hl; subst hl; exact .nil⟩
  | v :: vs, a, hc, hl, hA => by
    simp only [List.length_cons] at hl hA
    obtain ⟨X, hX⟩ := slot_of_clo (fe := fe) (lo := lo) (bt := bt) (hi := hi) hwf (i := a) (by omega)
      (by have := hA 0 (by omega); simpa using this) (hc v (List.mem_cons_self ..))
    obtain ⟨S, hS⟩ := argsR_fill (lo := lo) (bt := bt) (hi := hi) hwf hs vs (a + 1) (fun h hh => hc h (List.mem_cons_of_mem _ hh)) (by omega) (fun j hj => by
      have := hA (j + 1) (by omega)
      rw [List.getD_cons_succ] at this
      rw [← this]; congr 1; omega)
    exact ⟨X :: S, .cons (by omega) hX hS⟩

/-! ## The start -/

/-- The slots after both loops. -/
def coreFill (A : Area) (args : List Handle) (i : Nat) : Area := A.fillDown Area.nSlots ((args.take i).reverse ++ (args.drop i).reverse)

theorem coreFill_h {A : Area} (hw : A.Wf) {args : List Handle} {i : Nat} (hi : i ≤ args.length) (hk : args.length ≤ 512) (hx : ∀ x ∈ args, x < 2 ^ 32) :
    (∀ j, j < i → (coreFill A args i).h (Area.nSlots - 1 - j) = (args.take i).reverse.getD j 0) ∧
      (∀ j, j < args.length - i → (coreFill A args i).h (Area.nSlots - args.length + j) = (args.drop i).getD j 0) := by
  have hn : Area.nSlots = 1024 := rfl
  have hlen : ((args.take i).reverse ++ (args.drop i).reverse).length = args.length := by
    simp only [List.length_append, List.length_reverse, List.length_take, List.length_drop]; omega
  have hmem : ∀ x ∈ (args.take i).reverse ++ (args.drop i).reverse, x < 2 ^ 32 := by
    intro x h
    simp only [List.mem_append, List.mem_reverse] at h
    rcases h with h | h
    · exact hx x (List.mem_of_mem_take h)
    · exact hx x (List.mem_of_mem_drop h)
  have key := fun j => fillDown_h hw (n := Area.nSlots) (Nat.le_refl _) (by rw [hlen]; omega) hmem j
  rw [hlen] at key
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · unfold coreFill
    rw [key, ite_eq_left (by omega), show Area.nSlots - 1 - (Area.nSlots - 1 - j) = j by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_reverse, List.length_take]; omega), ← List.getD_eq_getElem?_getD]
  · unfold coreFill
    rw [key, ite_eq_left (by omega)]
    have hl1 : (args.take i).reverse.length = i := by simp only [List.length_reverse, List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl1]; omega), hl1,
      List.getElem?_reverse (by simp only [List.length_drop]; omega), ← List.getD_eq_getElem?_getD, List.length_drop]
    congr 1; omega

/-- The label at which the machine is entered. -/
def coreLab (L : Handle) : Lab := if L = 0 then .disp else .ldisp

/-- **The start is safe.** -/
theorem coreStart_safe {P : WmP} {σ : RState} {x : CoA} {A : Area} (hwf : σ.store.WF) (hP : P.fe = fe) (hw : P.want = false) (hA : A.Wf)
    (hk : x.args.length ≤ 512) (h : CoreOK fe σ x) (h32 : ∀ a ∈ x.args, a < 2 ^ 32) :
    Safe P σ.store (coreLab x.L) (wmCoreStart A x.b x.L x.args x.i) := by
  have hn : Area.nSlots = 1024 := rfl
  have h1 := h.i1
  have h2 := h.ik
  obtain ⟨hs1, hs2⟩ := coreFill_h hA h2 hk h32
  obtain ⟨T, T', hT, hL, hG⟩ := h.body
  have hsat : σ.store.lbr x.b < satLbr := by
    refine (noSat_iff hwf hT).2 ?_
    rcases hL with ⟨-, rfl⟩ | ⟨-, n, us, cv, v, hint, ks, ls, -, -, -, -, -, rfl⟩
    · exact hG.2
    · exact noSat_levels.1 hG.2
  have hsh : ∀ j, Area.h { coreFill A x.args x.i with nx := Area.recLo } j = (coreFill A x.args x.i).h j := fun _ => rfl
  have hhead : ∀ L0, LvS fe σ.store L0 T T' →
      HeadR fe σ.store (Area.nSlots - x.i) L0 (wmCoreStart A x.b x.L x.args x.i) := by
    intro L0 hL0
    obtain ⟨V, hV, hE⟩ := envR_fill (fe := fe) (A := (wmCoreStart A x.b x.L x.args x.i).A) (lo := Area.nSlots - x.i) (bt := placeLo 1)
      (hi := (wmCoreStart A x.b x.L x.args x.i).A.nx) hwf (x.args.take x.i).reverse Area.nSlots
      (fun a ha => h.args a (List.mem_of_mem_take (List.mem_reverse.1 ha))) (Nat.le_refl _)
      (by simp only [List.length_reverse, List.length_take]; omega)
      (fun j hj => by
        simp only [List.length_reverse, List.length_take] at hj
        exact (hsh _).trans (hs1 j (by omega)))
    obtain ⟨X, hX⟩ := argsR_fill (fe := fe) (A := (wmCoreStart A x.b x.L x.args x.i).A) (lo := Area.nSlots - x.i) (bt := placeLo 1)
      (hi := (wmCoreStart A x.b x.L x.args x.i).A.nx) (sb := Area.nSlots - x.i) hwf (by omega) (x.args.drop x.i) (Area.nSlots - x.args.length)
      (fun a ha => h.args a (List.mem_of_mem_drop ha)) (by simp only [List.length_drop]; omega)
      (fun j hj => by
        simp only [List.length_drop] at hj
        exact (hsh _).trans (hs2 j (by omega)))
    refine ⟨T, T', V, X, hT, hsat, hL0, ?_, hE, hX⟩
    rw [hV]
    simp only [List.length_reverse, List.length_take, Nat.min_eq_left h2]
    exact hG
  subst hP
  refine { wf := ?_, a := ?_, sb := Nat.sub_le _ _, e := by show Area.off Area.nSlots < _; decide, c := Nat.le_refl _, u := Nat.zero_le _, want := fun _ => hw,
           fr := .none (Nat.le_refl _), run0 := fun h => absurd rfl h, at' := ?_ }
  · have hf := fillDown_wf hA Area.nSlots ((x.args.take x.i).reverse ++ (x.args.drop x.i).reverse)
    exact ⟨hf.hp, hf.rc, Nat.le_refl _, by show Area.recLo ≤ _; decide, by show Area.recLo % 16 = 0; decide⟩
  · show Area.nSlots - x.args.length ≤ Area.nSlots - x.i
    omega
  · unfold coreLab
    split
    · rename_i h0
      show HeadR P.fe σ.store (Area.nSlots - x.i) 0 _
      exact hhead 0 (h0 ▸ hL)
    · rename_i h0
      exact ⟨hhead x.L hL, h0⟩

end ConLecheX86.F2.Prove.Head
