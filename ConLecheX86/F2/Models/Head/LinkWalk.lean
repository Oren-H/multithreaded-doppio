module

public import ConLecheX86.F2.Models.Head.LinkIota
import all ConLecheX86.F2.Models.Head.Force

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

/-- **What is asked of the walk that puts levels and values in at once**, where the state stands for the environment: its term, and it writes in the store alone. -/
def LrAt (P env : Env) (fe : EnvV) (lr : Handle → Handle → Array Handle → RM Handle) : Prop :=
  ∀ {L t : Handle} {args : Array Handle} {σ σ' : RState} {r : Handle} {T T' : Expr} {As : Array Expr}, KOKL P env fe σ → lr L t args σ = .ok (r, σ') →
    σ.store.decodeE t = some T → σ.store.lbr t = args.size → LvR σ.store env L T T' → ArgsDec σ.store args As →
    StG σ σ' ∧ σ'.store.WF ∧ σ'.store.decodeE r = some (T'.instantiateList As.toList.reverse)

open Classical in
/-- The walk, stopped where the state does not stand for the environment. -/
noncomputable def lrAt (P env : Env) (fe : EnvV) (lr : Handle → Handle → Array Handle → RM Handle) (L t : Handle) (args : Array Handle) : RM Handle :=
  fun σ => if KOKL P env fe σ then lr L t args σ else .error .exhausted

section

variable {P env : Env} {fe : EnvV} {lr : Handle → Handle → Array Handle → RM Handle}

theorem lrAt_eq {σ : RState} (h : KOKL P env fe σ) (L t : Handle) (args : Array Handle) : lrAt P env fe lr L t args σ = lr L t args σ := by
  unfold lrAt; rw [ite_eq_left h]

theorem lrAt_inv {σ : RState} {L t : Handle} {args : Array Handle} {q : Handle × RState} (h : lrAt P env fe lr L t args σ = .ok q) :
    KOKL P env fe σ ∧ lr L t args σ = .ok q := by
  unfold lrAt at h
  split at h
  · rename_i hk; exact ⟨hk, h⟩
  · cases h

theorem lrAt_ok (h : LrAt P env fe lr) : LrOK (LvE env) (lrAt P env fe lr) := by
  intro L t args σ σ' r T T' As hr _ ht hs hL ha
  obtain ⟨hk, hr⟩ := lrAt_inv hr
  obtain ⟨⟨st', n, rfl, g⟩, h2, h3⟩ := h hk hr ht hs hL ha
  exact ⟨h2, g.ext, h3⟩

theorem lrAt_grows (h : LrAt P env fe lr) : LrG (LvE env) (lrAt P env fe lr) := by
  intro L t args σ σ' r T T' As hr _ ht hs hL ha
  obtain ⟨hk, hr⟩ := lrAt_inv hr
  exact (h hk hr ht hs hL ha).1

theorem all_at {d lo bt : Nat} (hlr : LrAt P env fe lr) :
    (∀ (A : Area) (i : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmForceH lr A i σ = .ok (v, σ') → ∀ hi X, KOKL P env fe σ → A.Wf →
      SlotR (GdL d) (LvE env) σ.store A lo bt hi i X → wmForceH (lrAt P env fe lr) A i σ = .ok (v, σ')) ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (L : Handle) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstLH lr A t e L σ = .ok (v, σ') →
      ∀ hi T T' V, KOKL P env fe σ → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → LvE env σ.store L T T' →
        EnvR (GdL d) (LvE env) σ.store A lo bt hi e V → GdL d V.length T' → wmInstLH (lrAt P env fe lr) A t e L σ = .ok (v, σ')) ∧
    (∀ (A : Area) (e n : Nat) (σ : RState) (A' : Area) (σ' : RState), wmSlotsH lr A e n σ = .ok (A', σ') → ∀ hi V, KOKL P env fe σ → A.Wf →
      EnvR (GdL d) (LvE env) σ.store A lo bt hi e V → n ≤ V.length → wmSlotsH (lrAt P env fe lr) A e n σ = .ok (A', σ')) ∧
    (∀ (A : Area) (t : Handle) (e : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), wmInstH lr A t e σ = .ok (v, σ') → ∀ hi T V, KOKL P env fe σ → A.Wf →
      σ.store.decodeE t = some T → σ.store.lbr t < satLbr → EnvR (GdL d) (LvE env) σ.store A lo bt hi e V → GdL d V.length T →
        wmInstH (lrAt P env fe lr) A t e σ = .ok (v, σ')) := by
  have hR := relOK_link env d
  have spec := all_spec (lo := lo) (bt := bt) hR (lrAt_ok hlr)
  have grow := all_grows (lo := lo) (bt := bt) hR (lrAt_ok hlr) (lrAt_grows hlr)
  refine wmForceH.mutual_fixpoint_induct lr
    (motive_1 := fun f => ∀ (A : Area) (i : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), f A i σ = .ok (v, σ') → ∀ hi X, KOKL P env fe σ → A.Wf →
      SlotR (GdL d) (LvE env) σ.store A lo bt hi i X → wmForceH (lrAt P env fe lr) A i σ = .ok (v, σ'))
    (motive_2 := fun f => ∀ (A : Area) (t : Handle) (e : Nat) (L : Handle) (σ : RState) (v : Handle × Area) (σ' : RState), f A t e L σ = .ok (v, σ') →
      ∀ hi T T' V, KOKL P env fe σ → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → LvE env σ.store L T T' →
        EnvR (GdL d) (LvE env) σ.store A lo bt hi e V → GdL d V.length T' → wmInstLH (lrAt P env fe lr) A t e L σ = .ok (v, σ'))
    (motive_3 := fun f => ∀ (A : Area) (e n : Nat) (σ : RState) (A' : Area) (σ' : RState), f A e n σ = .ok (A', σ') → ∀ hi V, KOKL P env fe σ → A.Wf →
      EnvR (GdL d) (LvE env) σ.store A lo bt hi e V → n ≤ V.length → wmSlotsH (lrAt P env fe lr) A e n σ = .ok (A', σ'))
    (motive_4 := fun f => ∀ (A : Area) (t : Handle) (e : Nat) (σ : RState) (v : Handle × Area) (σ' : RState), f A t e σ = .ok (v, σ') → ∀ hi T V, KOKL P env fe σ →
      A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr → EnvR (GdL d) (LvE env) σ.store A lo bt hi e V → GdL d V.length T →
        wmInstH (lrAt P env fe lr) A t e σ = .ok (v, σ'))
    (RM.admissible_runs2 _) (RM.admissible_runs4 _) (RM.admissible_runs3 _) (RM.admissible_runs3 _) ?_ ?_ ?_ ?_
  · intro fL fI ihL ihI A i σ v σ' hrun hi X hk hA hs
    rw [wmForceH]
    dsimp only at hrun
    by_cases h0 : A.h i ≠ 0
    · rw [ite_eq_left h0] at hrun ⊢
      exact hrun
    rw [ite_eq_right h0] at hrun ⊢
    by_cases h1 : A.rh (A.p i) ≠ 0
    · rw [ite_eq_left h1] at hrun ⊢
      exact hrun
    rw [ite_eq_right h1] at hrun ⊢
    have inv : RecR (GdL d) (LvE env) σ.store A lo bt (A.p i) X := by
      cases hs with
      | node _ g0 _ _ => exact absurd g0 h0
      | rcd _ _ _ _ h => exact h
    obtain @⟨_, e, T, T', V, hm, a1, a2, a3, a4, a5, a6, a7⟩ := inv
    by_cases h2 : A.rl (A.p i) = 0
    · rw [ite_eq_left h2] at hrun ⊢
      obtain ⟨r, σ1, g1, g2⟩ := RM.bind_ok.mp hrun
      rw [h2] at a3
      obtain rfl := hR.zero a3
      have e1 := ihI _ _ _ _ _ _ g1 _ _ V hk hA a1 a2 (by rw [a4, Area.ix_off]; exact a5) a6
      rw [runBind e1]; exact g2
    · rw [ite_eq_right h2] at hrun ⊢
      obtain ⟨r, σ1, g1, g2⟩ := RM.bind_ok.mp hrun
      have e1 := ihL _ _ _ _ _ _ _ g1 _ _ _ V hk hA a1 a2 a3 (by rw [a4, Area.ix_off]; exact a5) a6
      rw [runBind e1]; exact g2
  · intro fS ihS A t e L σ v σ' hrun hi T T' V hk hA h1 hsat h2 hV hg
    obtain ⟨σ0, σ9, hget, hrun⟩ := RM.bind_ok.mp hrun
    cases hget
    obtain ⟨A1, σ1, hs, hrun⟩ := RM.bind_ok.mp hrun
    obtain ⟨r, σ2, hl, hrun⟩ := RM.bind_ok.mp hrun
    have hlb := (lbr_spec hk.wf h1).2 hsat
    have hn : σ.store.lbr t ≤ V.length := by rw [hlb, ← hR.range h2]; exact bounded_iff.mp (hR.bound hg)
    have e1 := ihS _ _ _ _ _ _ hs hi V hk hA hV hn
    obtain ⟨hB, -⟩ := spec.2.2.1 _ _ _ _ _ _ e1 hi V hk.wf hA hV hn
    have hk1 := ((grow.2.2.1 _ _ _ _ _ _ e1).2 hi V hk.wf hA hV hn).kok hk hB.wf
    rw [wmInstLH, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), runBind e1, asks_bind, runBind ((lrAt_eq hk1.asked _ _ _).trans hl)]
    exact hrun
  · intro fF fS ihF ihS A e n σ A' σ' hrun hi V hk hA hV hn
    rw [wmSlotsH.eq_def]
    cases n with
    | zero => exact hrun
    | succ n =>
      dsimp only at hrun ⊢
      obtain ⟨-, -, hsl⟩ := hV.get (List.getElem?_eq_getElem (show n < _ by lia))
      rw [show e - 1 - n = e - (n + 1) by lia] at hsl
      by_cases h0 : A.h (e - (n + 1)) ≠ 0
      · rw [ite_eq_left h0] at hrun ⊢
        exact ihS _ _ _ _ _ _ hrun hi V hk hA hV (by lia)
      · rw [ite_eq_right h0] at hrun ⊢
        obtain ⟨r, σ1, hf, hrun⟩ := RM.bind_ok.mp hrun
        have e1 := ihF _ _ _ _ _ hf _ _ hk hA hsl
        obtain ⟨hB, -⟩ := spec.1 _ _ _ _ _ e1 _ _ hk.wf hA hsl
        have hk1 := ((grow.1 _ _ _ _ _ e1).2 _ _ hk.wf hA hsl).kok hk hB.wf
        rw [runBind e1]
        exact ihS _ _ _ _ _ _ hrun hi V hk1 hB.awf (hV.keep hR.inst hR.ext (hB.keep lo)) (by lia)
  · intro fS ihS A t e σ v σ' hrun hi T V hk hA h1 hsat hV hg
    obtain ⟨σ0, σ9, hget, hrun⟩ := RM.bind_ok.mp hrun
    cases hget
    rw [wmInstH, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
    by_cases h0 : σ.store.lbr t = 0
    · rw [ite_eq_left h0] at hrun ⊢
      exact hrun
    · rw [ite_eq_right h0] at hrun ⊢
      obtain ⟨A1, σ1, hs, hrun⟩ := RM.bind_ok.mp hrun
      have hlb := (lbr_spec hk.wf h1).2 hsat
      have hn : σ.store.lbr t ≤ V.length := by rw [hlb]; exact bounded_iff.mp (hR.bound hg)
      rw [runBind (ihS _ _ _ _ _ _ hs hi V hk hA hV hn)]
      exact hrun

/-! ## The laws, and all together -/

/-- **`wm_force`.** -/
theorem force_at (hlr : LrAt P env fe lr) {d lo bt hi i : Nat} {A : Area} {X : Expr} {σ : RState} (hk : KOKL P env fe σ) (hw : A.Wf)
    (hs : SlotR (GdL d) (LvE env) σ.store A lo bt hi i X) :
    Runs P env fe σ (wmForceH lr A i) (fun st v => st.decodeE v.1 = some X ∧ v.1 ≠ 0 ∧ v.2.h i = v.1 ∧ Kp env d σ.store A 0 bt st v.2) :=
  fun v σ' hr => force_runs (lrAt_ok hlr) (lrAt_grows hlr) hk hw hs v σ' ((all_at (d := d) (lo := lo) (bt := bt) hlr).1 _ _ _ _ _ hr hi X hk hw hs)

/-- **`wm_inst`.** -/
theorem inst_at (hlr : LrAt P env fe lr) {d lo bt hi e : Nat} {A : Area} {t : Handle} {T : Expr} {V : List Expr} {σ : RState} (hk : KOKL P env fe σ) (hw : A.Wf)
    (ht : σ.store.decodeE t = some T) (hs : σ.store.lbr t < satLbr) (hE : EnvR (GdL d) (LvE env) σ.store A lo bt hi e V) (hg : GdL d V.length T) :
    Runs P env fe σ (wmInstH lr A t e) (fun st v => st.decodeE v.1 = some (T.instantiateList V) ∧ v.2.nx = A.nx ∧ Kp env d σ.store A 0 bt st v.2) :=
  fun v σ' hr => inst_runs (lrAt_ok hlr) (lrAt_grows hlr) hk hw ht hs hE hg v σ'
    ((all_at (d := d) (lo := lo) (bt := bt) hlr).2.2.2 _ _ _ _ _ _ hr hi T V hk hw ht hs hE hg)

end

/-- **What the head machine's link asks for**, as `fnsLink_of` says it, with the walk's laws where the state stands for the environment. -/
theorem fnsLink_walk {P env : Env} {w : WmP} {lr : Handle → Handle → Array Handle → RM Handle} (hC : RecForm lr w) (hlr : LrAt P env w.fe lr) (hR : LrRuns P env w.fe lr)
    (knot : KnotSpec P env w.fe w.eager w.k) (envwf : EnvWF env)
    (link : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env w.fe σ → w.fe.base.findH σ.store n = some c → w.fe.findV σ.store n = some c)
    (cvLen : ∀ {σ : RState} {k i : Handle} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}, KOKL P env w.fe σ →
      σ.constVal.get? k = some i → σ.store.decodeE k = some (.const K us) → env.find? K = some (.defnInfo cv v hint) → us.length = cv.levelParams.length)
    (seenBy : ∀ {σ : RState} (h : Handle) (i : Nat), KOKL P env w.fe σ → Runs P env w.fe σ (w.C.seenBy h i) (fun _ _ => True))
    (askRaw : ∀ {σ : RState} (h : Handle), KOKL P env w.fe σ → Runs P env w.fe σ (w.C.askRaw h) (fun _ _ => True))
    (enter : ∀ {σ : RState}, KOKL P env w.fe σ → Runs P env w.fe σ w.C.enter (fun _ _ => True))
    (leave : ∀ {σ : RState}, KOKL P env w.fe σ → Runs P env w.fe σ w.C.leave (fun _ _ => True))
    (num : ∀ {σ : RState} {n : Handle} {N : Name}, KOKL P env w.fe σ → σ.store.decodeN n = some N → w.C.num n ≤ 8 ∨ 24 < w.C.num n →
      N ≠ byteArraySizeName ∧ N ∉ natBinNames)
    (henv : ConLecheX86.Model.HeadEnv P) (hrec : ConLecheX86.Model.RecFree env)
    (numOp : ∀ {n : Handle}, 8 < w.C.num n → w.C.num n ≤ 22 → (natBinOpOfH? w.fe n).isSome = true) : FnsLink P env w where
  knot := knot
  envwf := envwf
  natk := henv.nat
  link := link
  cvLen := cvLen
  force := fun hk hw hs => by rw [hC.force]; exact force_at hlr hk hw hs
  inst := fun hk hw ht hs hE hg => by rw [hC.inst]; exact inst_at hlr hk hw ht hs hE hg
  lv := fun hk ht hL h => by rw [hC.lv]; exact Runs.asks (lv_runs hk.asked ht hL h)
  lr := by rw [hC.lr]; exact hR
  iota := fun hk hcv hrs hf hfP hc hr hl hm hw => by
    rw [hC.iota]
    refine fun o σ' ho => ?_
    obtain ⟨g1, g2, g3⟩ := iota_runs envwf knot link hk ⟨hcv, hrs, hf, hfP, hc, hr, hl.trans (ConLecheX86.Link.IotaRec.decCV_lps_length hcv).symm⟩ hm hw o σ' ho
    exact ⟨g1, g2, by cases o <;> exact g3⟩
  iotaRec := fun hk hcv hrs hf hc hus hl ha hn hw => by rw [hC.iotaRec]; exact iotaRec_runs envwf knot hk hcv hrs hf hc hus hl ha hn hw
  seenBy := seenBy
  askRaw := askRaw
  enter := enter
  leave := leave
  num := num
  opKind := fun h1 h2 => henv.ops _ _ h2 (natOpName_of_bin h1)
  opRec := fun h1 h2 => by have := (hrec _ _ _ _ _ _ h2).1; rw [natOpName_of_bin (.inl h1)] at this; cases this
  tabLv := fun hk h1 h2 => henv.tabLv hk (link hk) h1 h2
  tabSucc := fun hk h => henv.tabSucc hk h
  numOp := numOp
  head := fun hk hp hP h1 => by rw [hC.head]; exact wmHeadH_runs envwf ⟨henv.nat, link, num⟩ knot hk hp hP _ h1
  apps := fun hk hf hl => by rw [hC.apps]; exact ConLecheX86.Link.IP.mkAppN_runs _ hk hf hl
  keepHead := fun hk hp h1 h2 h3 => by rw [hC.keepHead]; exact keepHead_runs hk hp h1 h2 h3

end ConLecheX86.Link.Head
