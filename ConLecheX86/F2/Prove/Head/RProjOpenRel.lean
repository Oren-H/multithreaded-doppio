import ConLecheX86.F2.Prove.Head.FrBase
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.F2.Prove.Walk.GoModel

open Kraken.X64

open ConLeche ConLecheX86.Model
open ConLecheX86.Link ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.F2.Prove.Head.POpen

/-- **A term under an environment**: the top `e`, the slots at or above `lo`, the places of their records below `hi`. -/
def HdS (fe : EnvV) (st : Store) (A : Area) (lo hi : Nat) (t : Handle) (e : Nat) : Prop :=
  ∃ (bt : Nat) (T : Expr) (V : List Expr), st.decodeE t = some T ∧ st.lbr t < satLbr ∧ GdS V.length T ∧ EnvR GdS (LvS fe) st A lo bt hi e V

/-! ## The write of `wm_run__pv_lv` -/

/-- The record `o` with the term `v`, no levels to come. -/
def lvPut (A : Area) (o v : Nat) : Area := (A.setR o 0 v).setR o 3 0

section
variable {A : Area} {o v : Nat}

theorem recHi_of (hw : A.Wf) (hm : A.Made o) : o ≤ Area.recHi := by have := hm.hi; have := hw.hi; omega

theorem lvPut_wf (hw : A.Wf) : (lvPut A o v).Wf := (hw.setR _ _ _).setR _ _ _

theorem lvPut_made {o' : Nat} (h : A.Made o') : (lvPut A o v).Made o' := ⟨h.lo, h.hi, h.al⟩

theorem lvPut_r (hw : A.Wf) (hm : A.Made o) (hv : v < 2 ^ 32) {o' k : Nat} (h' : A.Made o') (hk : k < 4) :
    (lvPut A o v).r o' k = if o = o' ∧ 3 = k then 0 else if o = o' ∧ 0 = k then v else A.r o' k := by
  rw [lvPut, Area.r_setR (hw.setR _ _ _) hm.lo (recHi_of hw hm) hm.al h'.lo h'.al (by omega) hk (by omega),
    Area.r_setR hw hm.lo (recHi_of hw hm) hm.al h'.lo h'.al (by omega) hk hv]

end

structure LvPut (fe : EnvV) (st st' : Store) (A : Area) (o v : Nat) : Prop where
  wf : A.Wf
  made : A.Made o
  ext : st.Ext st'
  v32 : v < 2 ^ 32
  put : ∃ T T', st.decodeE (A.rt o) = some T ∧ LvS fe st (A.rl o) T T' ∧ st'.decodeE v = some T' ∧ st'.lbr v < satLbr

section
variable {fe : EnvV} {st st' : Store} {A : Area} {o v : Nat} {lo bt hi : Nat}

private theorem put_mk (P : LvPut fe st st' A o v) {o' e : Nat} {T T' : Expr} {V : List Expr} (hm : A.Made o') (h1 : st.decodeE (A.rt o') = some T)
    (hs : st.lbr (A.rt o') < satLbr) (h2 : LvS fe st (A.rl o') T T') (h3 : A.rtop o' = Area.off e) (hg : GdS V.length T')
    (hb : A.rh o' ≠ 0 → st.decodeE (A.rh o') = some (T'.instantiateList V)) (ih : EnvR GdS (LvS fe) st' (lvPut A o v) lo bt o' e V) :
    RecR GdS (LvS fe) st' (lvPut A o v) lo bt o' (T'.instantiateList V) := by
  have r1 := lvPut_r P.wf P.made P.v32 hm (k := 1) (by omega)
  have r2 := lvPut_r P.wf P.made P.v32 hm (k := 2) (by omega)
  have r0 := lvPut_r P.wf P.made P.v32 hm (k := 0) (by omega)
  have r3 := lvPut_r P.wf P.made P.v32 hm (k := 3) (by omega)
  simp only [show ¬ (3 = 1) by omega, show ¬ (0 = 1) by omega, show ¬ (3 = 2) by omega, show ¬ (0 = 2) by omega, show ¬ (3 = 0) by omega,
    show ¬ (0 = 3) by omega, and_false, and_true, ite_false] at r0 r1 r2 r3
  have g3 : (lvPut A o v).rtop o' = Area.off e := r1.trans h3
  have gb : (lvPut A o v).rh o' ≠ 0 → st'.decodeE ((lvPut A o v).rh o') = some (T'.instantiateList V) := fun h0 => by
    have e2 : (lvPut A o v).rh o' = A.rh o' := r2
    rw [e2] at h0 ⊢; exact decodeE_ext P.ext (hb h0)
  by_cases ho : o = o'
  · subst ho
    obtain ⟨T0, T0', q1, q2, q3, q4⟩ := P.put
    rw [ite_eq_left rfl] at r0 r3
    have e0 : (lvPut A o v).rt o = v := r0
    have e3 : (lvPut A o v).rl o = 0 := r3
    have hT : T = T0 := Option.some.inj (h1.symm.trans q1)
    subst hT
    have hT' : T' = T0' := (relOK_safe fe).det h2 q2
    subst hT'
    exact .mk (T := T') (lvPut_made hm) (by rw [e0]; exact q3) (by rw [e0]; exact q4) (by rw [e3]; exact .inl ⟨rfl, rfl⟩) g3 ih hg gb
  · simp only [ho, ite_false] at r0 r3
    have e0 : (lvPut A o v).rt o' = A.rt o' := r0
    have e3 : (lvPut A o v).rl o' = A.rl o' := r3
    exact .mk (T := T) (lvPut_made hm) (by rw [e0]; exact decodeE_ext P.ext h1) (by rw [e0, lbr_ext P.ext h1]; exact hs)
      (by rw [e3]; exact (relOK_safe fe).ext _ _ _ _ _ P.ext h2) g3 ih hg gb

/-- **An environment stands for the same values after the write.** -/
theorem LvPut.env (P : LvPut fe st st' A o v) {e : Nat} {V : List Expr} (h : EnvR GdS (LvS fe) st A lo bt hi e V) :
    EnvR GdS (LvS fe) st' (lvPut A o v) lo bt hi e V :=
  EnvR.rec (st := st) (A := A) (motive_1 := fun hi i X _ => SlotR GdS (LvS fe) st' (lvPut A o v) lo bt hi i X)
    (motive_2 := fun o' X _ => RecR GdS (LvS fe) st' (lvPut A o v) lo bt o' X)
    (motive_3 := fun hi e V _ => EnvR GdS (LvS fe) st' (lvPut A o v) lo bt hi e V)
    (fun hn h0 h1 hg => .node hn h0 (decodeE_ext P.ext h1) hg) (fun hn h0 hq hp _ ih => .rcd hn h0 hq hp ih)
    (fun hm h1 hs h2 h3 _ hg hb ih => put_mk P hm h1 hs h2 h3 hg hb ih) .nil (fun he hl _ _ ih ihE => .cons he hl ih ihE) h

theorem LvPut.hd (P : LvPut fe st st' A o v) {hi t e : Nat} (h : HdS fe st A lo hi t e) : HdS fe st' (lvPut A o v) lo hi t e := by
  obtain ⟨bt, T, V, h1, h2, h3, h4⟩ := h
  exact ⟨bt, T, V, decodeE_ext P.ext h1, by rw [lbr_ext P.ext h1]; exact h2, h3, P.env h4⟩

end

/-! ## The records with levels to come -/

/-- How many records have levels to come. -/
def lvLeft (A : Area) : Nat := (List.range 1034).countP (fun k => decide (A.rl (Area.recLo + 16 * k) ≠ 0))

theorem lvLeft_le (A : Area) : lvLeft A ≤ 1034 := by
  have := List.countP_le_length (p := fun k => decide (A.rl (Area.recLo + 16 * k) ≠ 0)) (l := List.range 1034)
  rwa [List.length_range] at this

private theorem countP_lt {p p' : Nat → Bool} {l : List Nat} (h : ∀ k ∈ l, p' k = true → p k = true) {k : Nat} (hk : k ∈ l) (h1 : p k = true) (h2 : p' k = false) :
    l.countP p' < l.countP p := by
  induction l with
  | nil => exact absurd hk (by simp)
  | cons a l ih =>
    have hle : l.countP p' ≤ l.countP p := by
      clear ih hk h1 h2
      have h' : ∀ k ∈ l, p' k = true → p k = true := fun k hk => h k (List.mem_cons_of_mem _ hk)
      clear h
      induction l with
      | nil => simp
      | cons b l ih =>
        have := ih (fun k hk => h' k (List.mem_cons_of_mem _ hk))
        have hb := h' b (by simp)
        simp only [List.countP_cons]
        cases hp' : p' b <;> cases hp : p b <;> simp_all <;> omega
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hk with rfl | hk
    · simp only [h1, h2]; simp; omega
    · have := ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) hk
      have ha := h a (by simp)
      cases hp' : p' a <;> cases hp : p a <;> simp_all <;> omega

theorem lvLeft_put {A : Area} {o v : Nat} (hw : A.Wf) (hm : A.Made o) (hl : A.rl o ≠ 0) (hv : v < 2 ^ 32) : lvLeft (lvPut A o v) < lvLeft A := by
  have hlo := hm.lo; have hhi := recHi_of hw hm; have hal := hm.al
  simp only [Area.recLo, Area.recHi] at hlo hhi
  have key : ∀ k, (lvPut A o v).rl (Area.recLo + 16 * k) = if o = Area.recLo + 16 * k then 0 else A.rl (Area.recLo + 16 * k) := by
    intro k
    show (lvPut A o v).r _ 3 = _
    rw [lvPut, Area.r_setR (hw.setR _ _ _) hm.lo (recHi_of hw hm) hm.al (by simp only [Area.recLo]; omega) (by simp only [Area.recLo]; omega) (by omega) (by omega) (by omega),
      Area.r_setR hw hm.lo (recHi_of hw hm) hm.al (by simp only [Area.recLo]; omega) (by simp only [Area.recLo]; omega) (by omega) (by omega) hv]
    by_cases h : o = Area.recLo + 16 * k <;> simp [h, Area.rl]
  refine countP_lt (k := (o - Area.recLo) / 16) (fun k _ h => ?_) (List.mem_range.mpr (by simp only [Area.recLo]; omega)) ?_ ?_
  · have h' := of_decide_eq_true h
    rw [key] at h'
    by_cases h0 : o = Area.recLo + 16 * k
    · rw [ite_eq_left h0] at h'; exact absurd rfl h'
    · rw [ite_eq_right h0] at h'; exact decide_eq_true h'
  · have e : Area.recLo + 16 * ((o - Area.recLo) / 16) = o := by simp only [Area.recLo]; omega
    rw [e]; exact decide_eq_true hl
  · have e : o = Area.recLo + 16 * ((o - Area.recLo) / 16) := by simp only [Area.recLo]; omega
    rw [key, ite_eq_left e]; rfl

/-! ## The structure behind a variable -/

/-- A closed node. -/
def Node0 (st : Store) (h : Handle) : Prop := ∃ T, st.decodeE h = some T ∧ GdS 0 T

/-- **The slot of a variable at the head**: a node, or a record with its term, its environment below it. -/
inductive SlotAns (fe : EnvV) (st : Store) (A : Area) (lo hi i : Nat) : Prop
  | node : A.h i ≠ 0 → Node0 st (A.h i) → SlotAns fe st A lo hi i
  | built : A.h i = 0 → A.Made (A.p i) → A.p i < hi → A.rh (A.p i) ≠ 0 → Node0 st (A.rh (A.p i)) → SlotAns fe st A lo hi i
  | lv : A.h i = 0 → A.Made (A.p i) → A.p i < hi → A.rh (A.p i) = 0 → A.rl (A.p i) ≠ 0 →
      (∃ T T', st.decodeE (A.rt (A.p i)) = some T ∧ st.lbr (A.rt (A.p i)) < satLbr ∧ LvS fe st (A.rl (A.p i)) T T') → SlotAns fe st A lo hi i
  | term (e : Nat) : A.h i = 0 → A.Made (A.p i) → A.p i < hi → A.rh (A.p i) = 0 → A.rl (A.p i) = 0 → A.rtop (A.p i) = Area.off e →
      HdS fe st A lo (A.p i) (A.rt (A.p i)) e → SlotAns fe st A lo hi i

theorem live_of_dec {st : Store} {h : Handle} {X : Expr} (hd : st.decodeE h = some X) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  show (st.viewE? h).isSome
  cases hv : st.viewE? h with
  | none => rw [hv] at hd; simp at hd
  | some v => rfl

theorem dec_bvar {st : Store} {h : Handle} {j : Nat} {X : Expr} (hv : st.viewE? h = some (.bvar j)) (hd : st.decodeE h = some X) : X = .bvar j := by
  rw [Store.decodeE.eq_def, hv] at hd
  simpa using hd.symm

/-- **A variable at the head**: its slot lies in the area. -/
theorem HdS.var {fe : EnvV} {st : Store} {A : Area} {lo hi t e j : Nat} (h : HdS fe st A lo hi t e) (hv : st.viewE? t = some (.bvar j)) :
    j < e ∧ e - 1 - j < Area.nSlots ∧ SlotAns fe st A lo hi (e - 1 - j) := by
  obtain ⟨bt, T, V, h1, h2, h3, h4⟩ := h
  obtain rfl := dec_bvar hv h1
  have hj : j < V.length := by simpa [Expr.looseBVarsBounded] using h3.1
  obtain ⟨q1, -, q3⟩ := h4.get (List.getElem?_eq_getElem hj)
  cases q3 with
  | node hn h0 hd hg => exact ⟨q1, hn, .node h0 ⟨_, hd, hg⟩⟩
  | rcd hn h0 _ hp hr =>
    refine ⟨q1, hn, ?_⟩
    have hgr := hr.good (relOK_safe fe).inst
    generalize hX : V[j] = X at hr hgr
    cases hr with
    | @mk _ e' T T' V' hm r1 rs r2 r3 rE rg rb =>
      by_cases hh : A.rh (A.p (e - 1 - j)) = 0
      · by_cases hl : A.rl (A.p (e - 1 - j)) = 0
        · rw [hl] at r2
          obtain rfl := (relOK_safe fe).zero r2
          exact .term e' h0 hm hp hh hl r3 ⟨bt, _, _, r1, rs, rg, rE⟩
        · exact .lv h0 hm hp hh hl ⟨T, T', r1, rs, r2⟩
      · exact .built h0 hm hp hh ⟨_, rb hh, hgr⟩

theorem Node0.live {st : Store} {h : Handle} (hn : Node0 st h) : LiveE st h := by
  obtain ⟨T, hd, -⟩ := hn; exact live_of_dec hd

/-- **The projection of a closed node, built**: a closed node. -/
theorem mkProjF2_ok {σ σ' : RState} (hwf : σ.store.WF) {S a r : Handle} {i : Nat} (hS : (σ.store.decodeN S).isSome) (ha : Node0 σ.store a)
    (hr : M3c.mkProjHF2 S i a σ = .ok (r, σ')) : σ'.store.viewE? r = some (.proj S i a) ∧ ∃ T, σ'.store.decodeE r = some T ∧ σ'.store.lbr r < satLbr ∧ GdS 0 T := by
  obtain ⟨T, hd, hg⟩ := ha
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hS
  obtain ⟨st', hi, rfl⟩ := ConLecheX86.Link.Red.runW_ok.mp (show Red.runW (·.mkProj2 S i a) σ = .ok (r, σ') from hr)
  obtain ⟨-, -, hn, -⟩ := ConLecheX86.Link.intern2_spec (v := .e (.proj S i a)) hwf ⟨hS, by rw [hd]; rfl⟩ hi
  obtain ⟨w', -, hK⟩ := ConLecheX86.Link.mkProj2_spec hwf hN hd hi
  have hgK : GdS 0 (.proj N i T) := ⟨by simpa [Expr.looseBVarsBounded] using hg.1, hg.2⟩
  exact ⟨by unfold Store.viewE?; rw [hn], _, hK, (noSat_iff w' hK).mpr hgK.2, hgK⟩

/-- A closed node at the head needs no environment. -/
theorem HdS.node0 {fe : EnvV} {st : Store} {A : Area} {lo hi t e : Nat} {T : Expr} (h : st.decodeE t = some T) (hs : st.lbr t < satLbr) (hg : GdS 0 T) :
    HdS fe st A lo hi t e := ⟨0, T, [], h, hs, hg, .nil⟩

/-- The structure of a projection under the projection's environment. -/
theorem HdS.proj {fe : EnvV} {st : Store} {A : Area} {lo hi t e : Nat} {S x : Handle} {i : Nat} (hwf : st.WF) (h : HdS fe st A lo hi t e)
    (hv : st.viewE? t = some (.proj S i x)) : HdS fe st A lo hi x e := by
  obtain ⟨bt, T, V, h1, h2, h3, h4⟩ := h
  have hr : st.lbr t = st.lbr x := ConLecheX86.F2.Prove.Walk.lbr_proj hwf hv
  rw [Store.decodeE.eq_def, hv] at h1
  dsimp only at h1
  split at h1
  case isFalse => exact absurd h1 (by simp)
  case isTrue hlt =>
    cases hn : below t S (st.decodeN S) with
    | none => rw [hn] at h1; simp [opt2] at h1
    | some sn =>
      cases hx : st.decodeE x with
      | none => rw [hn, hx] at h1; simp [opt2] at h1
      | some X =>
        rw [hn, hx] at h1
        simp only [opt2, Option.some.injEq] at h1
        subst h1
        exact ⟨bt, X, V, hx, by rw [← hr]; exact h2, ⟨by simpa [Expr.looseBVarsBounded] using h3.1, h3.2⟩, h4⟩

/-! ## The walk's equations -/

section
variable {P : WmP} {A : Area} {s₀ : Handle} {e₀ e : Nat} {x : Handle} {σ : RState}

theorem view_run {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := ConLecheX86.Link.Red.view_ok.2 ⟨hv, rfl⟩

theorem fv_other {v : NodeE} (hv : σ.store.viewE? x = some v) (hn : ∀ j, v ≠ .bvar j) : followVar P A s₀ e₀ x e σ = .ok ((A, x, e, false), σ) := by
  rw [followVar, runBind (view_run hv)]
  cases v with
  | bvar j => exact absurd rfl (hn j)
  | _ => rfl

variable {j : Nat} (hv : σ.store.viewE? x = some (.bvar j))
include hv

theorem fv_h (h : A.h (e - 1 - j) ≠ 0) : followVar P A s₀ e₀ x e σ = .ok ((A, A.h (e - 1 - j), e₀, true), σ) := by
  rw [followVar, runBind (view_run hv)]; simp only [ite_eq_left h]; rfl

theorem fv_rh (h : A.h (e - 1 - j) = 0) (h1 : A.rh (A.p (e - 1 - j)) ≠ 0) :
    followVar P A s₀ e₀ x e σ = .ok ((A, A.rh (A.p (e - 1 - j)), e₀, true), σ) := by
  rw [followVar, runBind (view_run hv)]; simp only [ite_eq_right (not_not_intro h), ite_eq_left h1]; rfl

theorem fv_rec (h : A.h (e - 1 - j) = 0) (h1 : A.rh (A.p (e - 1 - j)) = 0) (h2 : A.rl (A.p (e - 1 - j)) = 0) :
    followVar P A s₀ e₀ x e σ = followVar P A s₀ e₀ (A.rt (A.p (e - 1 - j))) (Area.ix (A.rtop (A.p (e - 1 - j)))) σ := by
  conv => lhs; rw [followVar]
  rw [runBind (view_run hv)]; simp only [ite_eq_right (not_not_intro h), ite_eq_right (not_not_intro h1), ite_eq_right (not_not_intro h2)]

theorem fv_lv {v : Handle} {σ' : RState} (h : A.h (e - 1 - j) = 0) (h1 : A.rh (A.p (e - 1 - j)) = 0) (h2 : A.rl (A.p (e - 1 - j)) ≠ 0)
    (hl : P.C.lv (A.rt (A.p (e - 1 - j))) (A.rl (A.p (e - 1 - j))) σ = .ok (v, σ')) :
    followVar P A s₀ e₀ x e σ = followVar P (lvPut A (A.p (e - 1 - j)) v) s₀ e₀ s₀ e₀ σ' := by
  conv => lhs; rw [followVar]
  rw [runBind (view_run hv)]; simp only [ite_eq_right (not_not_intro h), ite_eq_right (not_not_intro h1), ite_eq_left h2]
  rw [runBind hl]; rfl

end

end ConLecheX86.F2.Prove.Head.POpen
