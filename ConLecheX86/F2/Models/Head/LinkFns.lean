module

public import ConLecheX86.F2.Models.Head.LinkRel
public import ConLecheX86.F2.Models.Head.ForceLink
public import ConLecheX86.M3a.IotaLinkRec
import all ConLecheX86.F2.Models.Head.Force

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

def StG (σ σ' : RState) : Prop := ∃ st' n, σ' = { σ.cnt n with store := st' } ∧ Kept.Grows σ.store st'

theorem StG.refl (σ : RState) : StG σ σ := ⟨σ.store, σ.hm.w.deepSeen, rfl, .refl _⟩

theorem StG.trans {σ σ₁ σ₂ : RState} (h1 : StG σ σ₁) (h2 : StG σ₁ σ₂) : StG σ σ₂ := by
  obtain ⟨s1, n1, rfl, g1⟩ := h1
  obtain ⟨s2, n2, rfl, g2⟩ := h2
  exact ⟨s2, n2, rfl, g1.trans g2⟩

theorem StG.asked (σ : RState) : StG σ σ.asked := ⟨σ.store, σ.hm.w.deepSeen + 1#64, rfl, .refl _⟩

theorem StG.kok {P env : Env} {fe : EnvV} {σ σ' : RState} (h : StG σ σ') (hk : KOKL P env fe σ) (hwf : σ'.store.WF) : KOKL P env fe σ' := by
  obtain ⟨st', n, rfl, g⟩ := h
  exact KOKL.grow (s := σ.cnt n) (hk.hm _ rfl rfl) hwf g

theorem StG.decl {σ σ' : RState} (h : StG σ σ') : σ'.store.decl = σ.store.decl := by
  obtain ⟨st', n, rfl, g⟩ := h
  exact g.decl

/-- The walk that puts levels and values in at once writes in the store alone. -/
def LrG (Lv : Store → Handle → Expr → Expr → Prop) (lr : Handle → Handle → Array Handle → RM Handle) : Prop :=
  ∀ {L t : Handle} {args : Array Handle} {σ σ' : RState} {r : Handle} {T T' : Expr} {As : Array Expr}, lr L t args σ = .ok (r, σ') → σ.store.WF →
    σ.store.decodeE t = some T → σ.store.lbr t = args.size → Lv σ.store L T T' → ArgsDec σ.store args As → StG σ σ'

section Grow

variable {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {lo bt : Nat}

/-- **The four functions write in the store alone.** -/
theorem all_grows (hR : RelOK Gd Lv) {lr : Handle → Handle → Array Handle → RM Handle} (hlr : LrOK Lv lr) (hG : LrG Lv lr) :
    (∀ (A : Area) (i : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmForceH lr A i σ = .ok (v, σ') → wmForceH lr A i σ = .ok (v, σ') ∧
      ∀ hi X, σ.store.WF → A.Wf → SlotR Gd Lv σ.store A lo bt hi i X → StG σ σ') ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (L : Handle) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstLH lr A t e L σ = .ok (v, σ') →
      wmInstLH lr A t e L σ = .ok (v, σ') ∧ ∀ hi T T' V, σ.store.WF → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → Lv σ.store L T T' →
        EnvR Gd Lv σ.store A lo bt hi e V → Gd V.length T' → StG σ σ') ∧
    (∀ (A : Area) (e n : Nat) (σ : RState) (A' : Area) (σ' : RState), wmSlotsH lr A e n σ = .ok (A', σ') → wmSlotsH lr A e n σ = .ok (A', σ') ∧
      ∀ hi V, σ.store.WF → A.Wf → EnvR Gd Lv σ.store A lo bt hi e V → n ≤ V.length → StG σ σ') ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstH lr A t e σ = .ok (v, σ') → wmInstH lr A t e σ = .ok (v, σ') ∧
      ∀ hi T V, σ.store.WF → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → EnvR Gd Lv σ.store A lo bt hi e V → Gd V.length T → StG σ σ') := by
  have spec := all_spec (lo := lo) (bt := bt) hR hlr
  refine wmForceH.mutual_fixpoint_induct lr
    (motive_1 := fun f => ∀ (A : Area) (i : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), f A i σ = .ok (v, σ') → wmForceH lr A i σ = .ok (v, σ') ∧
      ∀ hi X, σ.store.WF → A.Wf → SlotR Gd Lv σ.store A lo bt hi i X → StG σ σ')
    (motive_2 := fun f => ∀ (A : Area) (t : Handle) (e : Nat) (L : Handle) (σ : RState) (v : Handle × Area) (σ' : RState), f A t e L σ = .ok (v, σ') →
      wmInstLH lr A t e L σ = .ok (v, σ') ∧ ∀ hi T T' V, σ.store.WF → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → Lv σ.store L T T' →
        EnvR Gd Lv σ.store A lo bt hi e V → Gd V.length T' → StG σ σ')
    (motive_3 := fun f => ∀ (A : Area) (e n : Nat) (σ : RState) (A' : Area) (σ' : RState), f A e n σ = .ok (A', σ') → wmSlotsH lr A e n σ = .ok (A', σ') ∧
      ∀ hi V, σ.store.WF → A.Wf → EnvR Gd Lv σ.store A lo bt hi e V → n ≤ V.length → StG σ σ')
    (motive_4 := fun f => ∀ (A : Area) (t : Handle) (e : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), f A t e σ = .ok (v, σ') → wmInstH lr A t e σ = .ok (v, σ') ∧
      ∀ hi T V, σ.store.WF → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → EnvR Gd Lv σ.store A lo bt hi e V → Gd V.length T → StG σ σ')
    (RM.admissible_runs2 _) (RM.admissible_runs4 _) (RM.admissible_runs3 _) (RM.admissible_runs3 _) ?_ ?_ ?_ ?_
  · intro fL fI ihL ihI A i σ v σ' hrun
    rw [wmForceH]
    dsimp only at hrun
    by_cases h0 : A.h i ≠ 0
    · rw [ite_eq_left h0] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      exact ⟨rfl, fun _ _ _ _ _ => .refl _⟩
    rw [ite_eq_right h0] at hrun ⊢
    by_cases h1 : A.rh (A.p i) ≠ 0
    · rw [ite_eq_left h1] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      exact ⟨rfl, fun _ _ _ _ _ => .refl _⟩
    rw [ite_eq_right h1] at hrun ⊢
    have inv : ∀ {hi : Nat} {X : Expr}, SlotR Gd Lv σ.store A lo bt hi i X → RecR Gd Lv σ.store A lo bt (A.p i) X := fun h => by
      cases h with
      | node _ g0 _ _ => exact absurd g0 h0
      | rcd _ _ _ _ h => exact h
    by_cases h2 : A.rl (A.p i) = 0
    · rw [ite_eq_left h2] at hrun ⊢
      obtain ⟨r, σ1, g1, g2⟩ := RM.bind_ok.mp hrun
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp g2
      obtain ⟨e1, k1⟩ := ihI _ _ _ _ _ _ g1
      refine ⟨by rw [runBind e1]; rfl, fun hi X hwf hA hs => ?_⟩
      obtain @⟨_, e, T, T', V, hm, a1, a2, a3, a4, a5, a6, a7⟩ := inv hs
      rw [h2] at a3
      obtain rfl := hR.zero a3
      rw [a4, Area.ix_off] at k1
      exact k1 _ _ _ hwf hA a1 a2 a5 a6
    · rw [ite_eq_right h2] at hrun ⊢
      obtain ⟨r, σ1, g1, g2⟩ := RM.bind_ok.mp hrun
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp g2
      obtain ⟨e1, k1⟩ := ihL _ _ _ _ _ _ _ g1
      refine ⟨by rw [runBind e1]; rfl, fun hi X hwf hA hs => ?_⟩
      obtain @⟨_, e, T, T', V, hm, a1, a2, a3, a4, a5, a6, a7⟩ := inv hs
      rw [a4, Area.ix_off] at k1
      exact k1 _ _ _ _ hwf hA a1 a2 a3 a5 a6
  · intro fS ihS A t e L σ v σ' hrun
    obtain ⟨σ0, σ9, hget, hrun⟩ := RM.bind_ok.mp hrun
    cases hget
    obtain ⟨A1, σ1, hs, hrun⟩ := RM.bind_ok.mp hrun
    obtain ⟨r, σ2, hl, hrun⟩ := RM.bind_ok.mp hrun
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
    obtain ⟨e1, k1⟩ := ihS _ _ _ _ _ _ hs
    refine ⟨by rw [wmInstLH, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), runBind e1, runBind hl]; rfl, fun hi T T' V hwf hA h1 hsat h2 hV hg => ?_⟩
    have hlb := (lbr_spec hwf h1).2 hsat
    have hn : σ.store.lbr t ≤ V.length := by rw [hlb, ← hR.range h2]; exact bounded_iff.mp (hR.bound hg)
    obtain ⟨hB, h0⟩ := spec.2.2.1 _ _ _ _ _ _ e1 hi V hwf hA hV hn
    have hV1 := hV.keep hR.inst hR.ext (hB.keep lo)
    exact ((k1 _ _ hwf hA hV hn).trans (.asked _)).trans (hG (σ := σ1.asked) hl hB.wf (decodeE_ext (hB.keep lo).ext h1) (by rw [asked_store, lbr_ext (hB.keep lo).ext h1]; simp [Area.hsBelow])
      (hR.ext _ _ _ _ _ (hB.keep lo).ext h2) (args_dec hV1 hn h0))
  · intro fF fS ihF ihS A e n σ A' σ' hrun
    rw [wmSlotsH.eq_def]
    cases n with
    | zero =>
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      exact ⟨rfl, fun _ _ _ _ _ _ => .refl _⟩
    | succ n =>
      dsimp only at hrun ⊢
      have sl : ∀ {hi : Nat} {V : List Expr}, EnvR Gd Lv σ.store A lo bt hi e V → n + 1 ≤ V.length → ∃ X, SlotR Gd Lv σ.store A lo bt hi (e - (n + 1)) X := fun hV hn => by
        obtain ⟨-, -, hsl⟩ := hV.get (List.getElem?_eq_getElem (show n < _ by lia))
        exact ⟨_, by rwa [show e - 1 - n = e - (n + 1) by lia] at hsl⟩
      by_cases h0 : A.h (e - (n + 1)) ≠ 0
      · rw [ite_eq_left h0] at hrun ⊢
        obtain ⟨e1, k1⟩ := ihS _ _ _ _ _ _ hrun
        exact ⟨e1, fun hi V hwf hA hV hn => k1 hi V hwf hA hV (by lia)⟩
      · rw [ite_eq_right h0] at hrun ⊢
        obtain ⟨r, σ1, hf, hrun⟩ := RM.bind_ok.mp hrun
        obtain ⟨e1, k1⟩ := ihF _ _ _ _ _ hf
        obtain ⟨e2, k2⟩ := ihS _ _ _ _ _ _ hrun
        refine ⟨by rw [runBind e1]; exact e2, fun hi V hwf hA hV hn => ?_⟩
        obtain ⟨X, hsl⟩ := sl hV hn
        obtain ⟨hB, -⟩ := spec.1 _ _ _ _ _ e1 _ _ hwf hA hsl
        exact (k1 _ _ hwf hA hsl).trans (k2 hi V hB.wf hB.awf (hV.keep hR.inst hR.ext (hB.keep lo)) (by lia))
  · intro fS ihS A t e σ v σ' hrun
    obtain ⟨σ0, σ9, hget, hrun⟩ := RM.bind_ok.mp hrun
    cases hget
    rw [wmInstH, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
    by_cases h0 : σ.store.lbr t = 0
    · rw [ite_eq_left h0] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      exact ⟨rfl, fun _ _ _ _ _ _ _ _ _ => .refl _⟩
    · rw [ite_eq_right h0] at hrun ⊢
      obtain ⟨A1, σ1, hs, hrun⟩ := RM.bind_ok.mp hrun
      obtain ⟨r, σ2, hl, hrun⟩ := RM.bind_ok.mp hrun
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
      obtain ⟨e1, k1⟩ := ihS _ _ _ _ _ _ hs
      refine ⟨by rw [runBind e1, runBind hl]; rfl, fun hi T V hwf hA h1 hsat hV hg => ?_⟩
      have hlb := (lbr_spec hwf h1).2 hsat
      have hn : σ.store.lbr t ≤ V.length := by rw [hlb]; exact bounded_iff.mp (hR.bound hg)
      obtain ⟨hB, h0⟩ := spec.2.2.1 _ _ _ _ _ _ e1 hi V hwf hA hV hn
      have hV1 := hV.keep hR.inst hR.ext (hB.keep lo)
      obtain ⟨cn, hl⟩ := askRangeH_ok hl
      obtain ⟨st', hw, rfl⟩ := Red.runW_ok.mp hl
      obtain ⟨-, g2, -⟩ := instRevRangeW_spec hB.wf (decodeE_ext (hB.keep lo).ext h1) (args_dec hV1 hn h0) hw
      exact (k1 _ _ hwf hA hV hn).trans ⟨st', cn, rfl, g2⟩

end Grow

section Laws

variable {P env : Env} {fe : EnvV} {σ : RState} {d : Nat}

theorem Kp.built {bt : Nat} {A A' : Area} {σ' : RState} (h : Built (GdL d) (LvE env) bt A σ A' σ') : Kp env d σ.store A 0 bt σ'.store A' :=
  .ofKeep h.awf (Nat.le_of_eq h.nx.symm) (fun lo _ => { h.keep lo with h := fun _ s => (h.keep lo).h (.inr trivial) s, p := fun _ s => (h.keep lo).p (.inr trivial) s })
    fun o k hm h1 h2 => h.low o k hm.lo hm.al h1 h2

variable {lr : Handle → Handle → Array Handle → RM Handle}

/-- **`wm_force`.** -/
theorem force_runs (hlr : LrOK (LvE env) lr) (hG : LrG (LvE env) lr) {A : Area} {lo bt hi i : Nat} {X : Expr} (hk : KOKL P env fe σ) (hw : A.Wf)
    (hs : SlotR (GdL d) (LvE env) σ.store A lo bt hi i X) :
    Runs P env fe σ (wmForceH lr A i) (fun st v => st.decodeE v.1 = some X ∧ v.1 ≠ 0 ∧ v.2.h i = v.1 ∧ Kp env d σ.store A 0 bt st v.2) := fun v σ' hr => by
  obtain ⟨h1, h2, h3, h4⟩ := (all_spec (lo := lo) (bt := bt) (relOK_link env d) hlr).1 _ _ _ _ _ hr hi X hk.wf hw hs
  have h5 := ((all_grows (lo := lo) (bt := bt) (relOK_link env d) hlr hG).1 _ _ _ _ _ hr).2 hi X hk.wf hw hs
  exact ⟨h5.kok hk h1.wf, (h1.keep lo).ext, h2, h3, h4, .built h1⟩

/-- **`wm_inst`.** -/
theorem inst_runs (hlr : LrOK (LvE env) lr) (hG : LrG (LvE env) lr) {A : Area} {t : Handle} {e lo bt hi : Nat} {T : Expr} {V : List Expr} (hk : KOKL P env fe σ) (hw : A.Wf)
    (ht : σ.store.decodeE t = some T) (hs : σ.store.lbr t < satLbr) (hE : EnvR (GdL d) (LvE env) σ.store A lo bt hi e V) (hg : GdL d V.length T) :
    Runs P env fe σ (wmInstH lr A t e) (fun st v => st.decodeE v.1 = some (T.instantiateList V) ∧ v.2.nx = A.nx ∧ Kp env d σ.store A 0 bt st v.2) := fun v σ' hr => by
  obtain ⟨h1, h2⟩ := (all_spec (lo := lo) (bt := bt) (relOK_link env d) hlr).2.2.2 _ _ _ _ _ _ hr hi T V hk.wf hw ht hs hE hg
  have h5 := ((all_grows (lo := lo) (bt := bt) (relOK_link env d) hlr hG).2.2.2 _ _ _ _ _ _ hr).2 hi T V hk.wf hw ht hs hE hg
  exact ⟨h5.kok hk h1.wf, (h1.keep lo).ext, h2, h1.nx, .built h1⟩

/-- **`wm_lv`.** -/
theorem lv_runs {t L : Handle} {T T' : Expr} (hk : KOKL P env fe σ) (ht : σ.store.decodeE t = some T) (hL : L ≠ 0) (h : LvR σ.store env L T T') :
    Runs P env fe σ (wmLvH fe t L) (fun st v => st.decodeE v = some T') := by
  rcases h with ⟨h0, _⟩ | ⟨_, K, us, cv, v, hint, g1, g2, _, rfl⟩
  · exact absurd h0 hL
  · exact Hand.Link.ProjLazy.constInstH_runs hk g1 g2 ht

/-- **`iota_rec`** on the arguments up to the major. -/
theorem iotaRec_runs {eager : Bool} {k : KnotH} (henv : EnvWF env) (hkn : KnotSpec P env fe eager k) {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {K : Name} {US : List Level} {as : List Handle} {As : List Expr} {CV : ConstantVal} {rs : List RecRule}
    (hk : KOKL P env fe σ) (hcv : σ.store.decCV cv = some CV) (hrs : rules.mapM σ.store.decRule = some rs) (hf : env.find? K = some (.recInfo CV mI rP isK rs)) (hc : σ.store.decodeN c = some K) (hus : σ.store.decodeLs us = some US) (hl : US.length = cv.lps.length)
    (ha : σ.store.decodeList as = some As) (hn : As.length = mI + 1) (hw : ∀ a ∈ As, a.WScoped d) :
    Runs P env fe σ (iotaRecH fe eager k d c us cv mI rP isK rules as.toArray) (fun st o => ∃ oE,
      ConLeche.iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const K US) As) = .ok oE ∧ OptSim d st o oE) := by
  have hlen : As.length = as.length := rd_mapM_length ha
  have h : Runs P env fe σ (iotaRecH fe eager k d c us cv mI rP isK rules as.toArray) (fun st o => ∃ oE, SimOE d st o oE ∧
      ConLeche.iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const K US) (As.take (mI + 1))) = .ok oE) :=
    IotaRec.iotaRecH_runs_rec (d := d) henv hkn (args := as.toArray) hk hcv hrs hf hc hus hl (by simp; lia) (argsE := As) (IotaRec.decL_iff.mpr ha) hw
  refine h.mono fun st o _ h => ?_
  obtain ⟨oE, h1, h2⟩ := h
  rw [List.take_of_length_le (Nat.le_of_eq hn)] at h2
  refine ⟨oE, h2, ?_⟩
  cases o <;> cases oE
  · rfl
  · exact h1.elim
  · exact h1.elim
  · exact ⟨_, h1.1, rfl, h1.2⟩

end Laws

end ConLecheX86.Link.Head
