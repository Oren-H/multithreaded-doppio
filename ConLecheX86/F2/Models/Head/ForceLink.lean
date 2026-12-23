module

public import ConLecheX86.F2.Models.Head.Force
public import ConLecheX86.M3a.InstRevLink
import all ConLecheX86.F2.Models.Head.Force
import ConLeche.Verify.Cached.Erase

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- The bound of the variables, as a number and as a test. -/
theorem bounded_iff : ∀ {e : Expr} {n : Nat}, e.looseBVarsBounded n = true ↔ e.bvarBound ≤ n := by
  intro e
  induction e with
  | bvar i => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, decide_eq_true_eq]; omega
  | app f a ih1 ih2 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2]; omega
  | lam t b ih1 ih2 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2]; omega
  | forallE t b ih1 ih2 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2]; omega
  | letE t v b ih1 ih2 ih3 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2, ih3]; omega
  | proj sn i s ih => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, ih]
  | _ => intro n; simp [Expr.looseBVarsBounded, Expr.bvarBound]

/-- The handle of a term is a number of 32 bits, not 0. -/
theorem dec_bounds {st : Store} (hwf : st.WF) {h : Handle} {X : Expr} (hd : st.decodeE h = some X) : h ≠ 0 ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ : ∃ v, st.viewE? h = some v := by
    rw [Store.decodeE.eq_def] at hd
    cases hv : st.viewE? h with
    | none => rw [hv] at hd; simp at hd
    | some v => exact ⟨v, rfl⟩
  cases hn : st.nodes[h]? with
  | none => simp [Store.viewE?, Store.node?, hn] at hv
  | some ent =>
    have h1 := hwf.span h ent hn
    have h2 := Node.words_pos ent.node
    have h3 := hwf.top_le
    have h4 := hwf.cap_le
    simp only [Handle] at h1 ⊢
    exact ⟨by omega, by omega⟩

/-- What is asked of the walk that puts levels and values in at once. -/
def LrOK (Lv : Store → Handle → Expr → Expr → Prop) (lr : Handle → Handle → Array Handle → RM Handle) : Prop :=
  ∀ {L t : Handle} {args : Array Handle} {σ σ' : RState} {r : Handle} {T T' : Expr} {As : Array Expr}, lr L t args σ = .ok (r, σ') → σ.store.WF →
    σ.store.decodeE t = some T → σ.store.lbr t = args.size → Lv σ.store L T T' → ArgsDec σ.store args As →
    σ'.store.WF ∧ σ.store.Ext σ'.store ∧ σ'.store.decodeE r = some (T'.instantiateList As.toList.reverse)

section

variable (Gd : Nat → Expr → Prop) (Lv : Store → Handle → Expr → Expr → Prop) (bt : Nat)

/-- What a run keeps. -/
structure Built (A : Area) (σ : RState) (A' : Area) (σ' : RState) : Prop where
  wf : σ'.store.WF
  awf : A'.Wf
  nx : A'.nx = A.nx
  /-- every slot, record and environment, whatever its bounds -/
  keep : ∀ lo, Keep Gd Lv σ.store A lo (fun _ => True) σ'.store A'
  /-- the words of the places below `bt` -/
  low : ∀ o k, Area.recLo ≤ o → o % 16 = 0 → o < bt → k < 4 → A'.r o k = A.r o k

end

variable {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {lo bt hi : Nat}

theorem Built.refl {A : Area} {σ : RState} (h : σ.store.WF) (hA : A.Wf) : Built Gd Lv bt A σ A σ :=
  ⟨h, hA, rfl, fun _ => Keep.ofExt (Store.Ext.refl _) _, fun _ _ _ _ _ _ => rfl⟩

theorem Built.trans (hR : RelOK Gd Lv) {A A1 A2 : Area} {σ σ1 σ2 : RState} (h1 : Built Gd Lv bt A σ A1 σ1) (h2 : Built Gd Lv bt A1 σ1 A2 σ2) :
    Built Gd Lv bt A σ A2 σ2 := ⟨h2.wf, h2.awf, h2.nx.trans h1.nx, fun lo => (h1.keep lo).trans hR.inst hR.ext (h2.keep lo),
    fun o k g1 g2 g3 g4 => (h2.low o k g1 g2 g3 g4).trans (h1.low o k g1 g2 g3 g4)⟩

/-- A slot that has been built stays built. -/
theorem Built.ne0 {A A' : Area} {σ σ' : RState} (h : Built Gd Lv bt A σ A' σ') {i : Nat} {X : Expr} (hs : SlotR Gd Lv σ.store A lo bt hi i X) (h0 : A.h i ≠ 0) :
    A'.h i ≠ 0 := by
  rcases (h.keep lo).h (.inr trivial) hs with e | e
  · rw [e]; exact h0
  · exact e.1

theorem RM.admissible_runs4 {α : Type} {A B C D : Type} (Q : A → B → C → D → RState → α → RState → Prop) :
    Lean.Order.admissible (fun f : A → B → C → D → RM α => ∀ a b c d σ v σ', f a b c d σ = .ok (v, σ') → Q a b c d σ v σ') :=
  Lean.Order.admissible_pi_apply (P := fun a (g : B → C → D → RM α) => ∀ b c d σ v σ', g b c d σ = .ok (v, σ') → Q a b c d σ v σ')
    (fun a => RM.admissible_runs3 (Q a))

/-- The handles below a top decode to the environment's values, the variable of the largest number first. -/
theorem args_dec {st : Store} {A : Area} {e n : Nat} {V : List Expr} (hE : EnvR Gd Lv st A lo bt hi e V) (hn : n ≤ V.length)
    (h0 : ∀ j, j < n → A.h (e - 1 - j) ≠ 0) : ArgsDec st (A.hsBelow e n) (V.take n).reverse.toArray := by
  refine ⟨by simp [Area.hsBelow, Nat.min_eq_left hn], fun k hk hk' => ?_⟩
  have hkn : k < n := by simpa [Area.hsBelow] using hk
  have hg : V[n - 1 - k]? = some (V[n - 1 - k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  obtain ⟨g1, -, g3⟩ := hE.get hg
  have hlen : n ≤ e := by
    have := (hE.get (List.getElem?_eq_getElem (show n - 1 < V.length by omega))).1; omega
  have hix : e - 1 - (n - 1 - k) = e - n + k := by omega
  rw [hix] at g3
  have hh := h0 (n - 1 - k) (by omega)
  rw [hix] at hh
  have hA : (A.hsBelow e n)[k]'hk = A.h (e - n + k) := by simp [Area.hsBelow]
  have hV : (V.take n).reverse.toArray[k]'hk' = V[n - 1 - k]'(by omega) := by
    simp only [List.getElem_toArray, List.getElem_reverse, List.getElem_take, List.length_take, Nat.min_eq_left hn]
  rw [hA, hV]
  cases g3 with
  | node _ _ h1 _ => exact h1
  | rcd _ h1 _ _ _ => exact absurd h1 hh

/-- **The four functions, one level**: what each run gives. -/
theorem all_spec (hR : RelOK Gd Lv) {lr : Handle → Handle → Array Handle → RM Handle} (hlr : LrOK Lv lr) :
    (∀ (A : Area) (i : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmForceH lr A i σ = .ok (v, σ') → ∀ hi X, σ.store.WF → A.Wf →
      SlotR Gd Lv σ.store A lo bt hi i X → Built Gd Lv bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some X ∧ v.1 ≠ 0 ∧ v.2.h i = v.1) ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (L : Handle) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstLH lr A t e L σ = .ok (v, σ') →
      ∀ hi T T' V, σ.store.WF → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → Lv σ.store L T T' → EnvR Gd Lv σ.store A lo bt hi e V → Gd V.length T' →
      Built Gd Lv bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some (T'.instantiateList V)) ∧
    (∀ (A : Area) (e n : Nat) (σ : RState) (A' : Area) (σ' : RState), wmSlotsH lr A e n σ = .ok (A', σ') → ∀ hi V, σ.store.WF → A.Wf →
      EnvR Gd Lv σ.store A lo bt hi e V → n ≤ V.length → Built Gd Lv bt A σ A' σ' ∧ ∀ j, j < n → A'.h (e - 1 - j) ≠ 0) ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstH lr A t e σ = .ok (v, σ') → ∀ hi T V, σ.store.WF → A.Wf →
      σ.store.decodeE t = some T → σ.store.lbr t < satLbr → EnvR Gd Lv σ.store A lo bt hi e V → Gd V.length T →
      Built Gd Lv bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some (T.instantiateList V)) := by
  refine wmForceH.mutual_fixpoint_induct lr _ _ _ _ (RM.admissible_runs2 _) (RM.admissible_runs4 _) (RM.admissible_runs3 _) (RM.admissible_runs3 _)
    ?_ ?_ ?_ ?_
  · intro fL fI ihL ihI A i σ v σ' hrun hi X hwf hA hs
    simp only at hrun
    have hin : i < Area.nSlots := by cases hs <;> assumption
    split at hrun
    · rename_i h0
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      refine ⟨Built.refl hwf hA, ?_, h0, rfl⟩
      cases hs with
      | node _ _ h1 _ => exact h1
      | rcd _ h1 _ _ _ => exact absurd h1 h0
    · rename_i h0
      have h0 : A.h i = 0 := by simpa using h0
      have hr : RecR Gd Lv σ.store A lo bt (A.p i) X := by
        cases hs with
        | node _ g0 _ _ => exact absurd h0 g0
        | rcd _ _ _ _ h => exact h
      have hr0 := hr
      have hq : bt ≤ A.p i := by
        cases hs with
        | node _ g0 _ _ => exact absurd h0 g0
        | rcd _ _ h _ _ => exact h
      obtain @⟨_, e, T, T', V, hm, h1, hsat, h2, h3, hV, hg, hb⟩ := hr
      have fin : ∀ {A1 : Area} {σ1 : RState} {r : Handle}, Built Gd Lv bt A σ A1 σ1 → σ1.store.decodeE r = some (T'.instantiateList V) →
          Built Gd Lv bt A σ ((A1.setR (A.p i) 2 r).setH i r) σ1 ∧ σ1.store.decodeE r = some (T'.instantiateList V) ∧ r ≠ 0 ∧
            ((A1.setR (A.p i) 2 r).setH i r).h i = r := by
        intro A1 σ1 r hB hd
        obtain ⟨hr0', hr32⟩ := dec_bounds hB.wf hd
        have hm1 := (hB.keep lo).made hm
        have hle : A.p i ≤ Area.recHi := by have := hm1.hi; have := hB.awf.hi; omega
        have w1 := hB.awf.setR (A.p i) 2 r
        have k1 : ∀ l, Keep Gd Lv σ1.store A1 l (fun _ => True) σ1.store (A1.setR (A.p i) 2 r) := fun l =>
          Keep.force hR.inst hB.awf hm1 hr32 hd (fun _ Y hY => hY.det hR (hr0.keep hR.inst hR.ext (hB.keep lo))) _
        have hs1 : SlotR Gd Lv σ1.store (A1.setR (A.p i) 2 r) lo bt hi i (T'.instantiateList V) :=
          (hs.keep hR.inst hR.ext (hB.keep lo) (.inr trivial)).keep hR.inst hR.ext (k1 lo) (.inr trivial)
        have k2 : ∀ l, Keep Gd Lv σ1.store (A1.setR (A.p i) 2 r) l (fun _ => True) σ1.store ((A1.setR (A.p i) 2 r).setH i r) := fun l =>
          Keep.forceSlot w1 hin hr32 hr0' hd (fun _ _ Y hY => hY.det hR hs1) _
        exact ⟨⟨hB.wf, w1.setH i r, hB.nx, fun l => ((hB.keep l).trans hR.inst hR.ext (k1 l)).trans hR.inst hR.ext (k2 l),
          fun o k g1 g2 g3 g4 => by
            show (A1.setR (A.p i) 2 r).r o k = _
            rw [Area.r_setR hB.awf hm.lo hle hm.al g1 g2 (by omega) g4 hr32, ite_eq_right (by omega)]
            exact hB.low o k g1 g2 g3 g4⟩, hd, hr0',
          by rw [Area.h_setH w1 hin hr32, ite_eq_left rfl]⟩
      split at hrun
      · rename_i hrh
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
        have hd := hb hrh
        have hl := (dec_bounds hwf hd).2
        exact ⟨⟨hwf, hA.setH _ _, rfl, fun _ => Keep.forceSlot hA hin hl hrh hd (fun _ _ Y hY => hY.det hR hs) _, fun _ _ _ _ _ _ => rfl⟩, hd, hrh,
          by rw [Area.h_setH hA hin hl, ite_eq_left rfl]⟩
      · split at hrun
        · rename_i hrl
          obtain ⟨⟨r, A1⟩, σ1, hr1, hrun⟩ := RM.bind_ok.mp hrun
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
          rw [hrl] at h2
          obtain rfl := hR.zero h2
          rw [h3, Area.ix_off] at hr1
          obtain ⟨hB, hd⟩ := ihI _ _ _ _ _ _ hr1 _ _ _ hwf hA h1 hsat hV hg
          exact fin hB hd
        · obtain ⟨⟨r, A1⟩, σ1, hr1, hrun⟩ := RM.bind_ok.mp hrun
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
          rw [h3, Area.ix_off] at hr1
          obtain ⟨hB, hd⟩ := ihL _ _ _ _ _ _ _ hr1 _ _ _ _ hwf hA h1 hsat h2 hV hg
          exact fin hB hd
  · intro fS ihS A t e L σ v σ' hrun hi T T' V hwf hA h1 hsat h2 hV hg
    obtain ⟨σ0, σ9, hget, hrun⟩ := RM.bind_ok.mp hrun
    cases hget
    have hlb := (lbr_spec hwf h1).2 hsat
    have hb' : T'.looseBVarsBounded (σ.store.lbr t) = true := by rw [bounded_iff, hR.range h2, hlb]; exact Nat.le_refl _
    have hn : σ.store.lbr t ≤ V.length := by rw [hlb, ← hR.range h2]; exact bounded_iff.mp (hR.bound hg)
    obtain ⟨A1, σ1, hs, hrun⟩ := RM.bind_ok.mp hrun
    obtain ⟨r, σ2, hl, hrun⟩ := RM.bind_ok.mp hrun
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
    obtain ⟨hB, h0⟩ := ihS _ _ _ _ _ _ hs hi V hwf hA hV hn
    have hV1 := hV.keep hR.inst hR.ext (hB.keep lo)
    obtain ⟨g1, g2, g3⟩ := hlr hl hB.wf (decodeE_ext (hB.keep lo).ext h1) (by rw [lbr_ext (hB.keep lo).ext h1]; simp [Area.hsBelow])
      (hR.ext _ _ _ _ _ (hB.keep lo).ext h2) (args_dec hV1 hn h0)
    refine ⟨⟨g1, hB.awf, hB.nx, fun l => (hB.keep l).trans hR.inst hR.ext (Keep.ofExt g2 _), hB.low⟩, ?_⟩
    rw [g3]; simp only [List.reverse_reverse]; rw [inst_take hb']
  · intro fF fS ihF ihS A e n σ A' σ' hrun hi V hwf hA hV hn
    cases n with
    | zero =>
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      exact ⟨Built.refl hwf hA, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n =>
      simp only at hrun
      obtain ⟨-, -, hsl⟩ := hV.get (List.getElem?_eq_getElem (show n < V.length by omega))
      have hix : e - 1 - n = e - (n + 1) := by omega
      rw [hix] at hsl
      split at hrun
      · rename_i h0
        obtain ⟨hB, h1⟩ := ihS _ _ _ _ _ _ hrun hi V hwf hA hV (by omega)
        refine ⟨hB, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h1 j h
        · rw [hix]; exact hB.ne0 hsl h0
      · obtain ⟨⟨r, A1⟩, σ1, hf, hrun⟩ := RM.bind_ok.mp hrun
        obtain ⟨hB, hd, h0, hh⟩ := ihF _ _ _ _ _ hf _ _ hwf hA hsl
        have hV1 := hV.keep hR.inst hR.ext (hB.keep lo)
        obtain ⟨hB2, h1⟩ := ihS _ _ _ _ _ _ hrun hi V hB.wf hB.awf hV1 (by omega)
        refine ⟨hB.trans hR hB2, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h1 j h
        · rw [hix]
          exact hB2.ne0 (hsl.keep hR.inst hR.ext (hB.keep lo) (.inr trivial)) (by show A1.h _ ≠ 0; rw [hh]; exact h0)
  · intro fS ihS A t e σ v σ' hrun hi T V hwf hA h1 hsat hV hg
    obtain ⟨σ0, σ9, hget, hrun⟩ := RM.bind_ok.mp hrun
    cases hget
    have hlb := (lbr_spec hwf h1).2 hsat
    have hb' : T.looseBVarsBounded (σ.store.lbr t) = true := by rw [bounded_iff, hlb]; exact Nat.le_refl _
    have hn : σ.store.lbr t ≤ V.length := by rw [hlb]; exact bounded_iff.mp (hR.bound hg)
    split at hrun
    · rename_i h0
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      refine ⟨Built.refl hwf hA, ?_⟩
      rw [Expr.instantiateList_eq_self (by rw [← h0]; exact hb')]; exact h1
    · obtain ⟨A1, σ1, hs, hrun⟩ := RM.bind_ok.mp hrun
      obtain ⟨r, σ2, hl, hrun⟩ := RM.bind_ok.mp hrun
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      obtain ⟨hB, h0⟩ := ihS _ _ _ _ _ _ hs hi V hwf hA hV hn
      have hV1 := hV.keep hR.inst hR.ext (hB.keep lo)
      obtain ⟨st', hw, rfl⟩ := Red.runW_ok.mp hl
      obtain ⟨g1, g2, g3⟩ := instRevRangeW_spec_ext hB.wf (decodeE_ext (hB.keep lo).ext h1) (args_dec hV1 hn h0) hw
      refine ⟨⟨g1, hB.awf, hB.nx, fun l => (hB.keep l).trans hR.inst hR.ext (Keep.ofExt g2 _), hB.low⟩, ?_⟩
      show st'.decodeE r = _
      rw [g3]
      have hsz : ((V.take (σ.store.lbr t)).reverse.toArray).extract 0 (σ.store.lbr t) = (V.take (σ.store.lbr t)).reverse.toArray := by
        apply Array.extract_eq_self_of_le; simp [Nat.min_eq_left hn]
      rw [hsz]; simp only [List.reverse_reverse]; rw [inst_take hb']

end ConLecheX86.Link.Head
