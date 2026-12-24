module

public import ConLecheX86.F2.Models.Head.LinkConst

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds loop_mono)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

/-! ## The nodes of the arguments -/

section Slots

variable {env : Env} {d : Nat} {st : Store} {A : Area} {lo bt hi : Nat}

/-- **A slot gets the node that its record has been built to**: it stands for what it stood for. -/
theorem fillNode_spec (hwf : st.WF) (hA : A.Wf) {i : Nat} {X : Expr} (hs : SlotR (GdL d) (LvE env) st A lo bt hi i X) (h0 : A.nodeOf i ≠ 0) (bt' : Nat) :
    Kp env d st A 0 bt' st (A.fillNode i) ∧ st.decodeE (A.nodeOf i) = some X ∧ (A.fillNode i).h i = A.nodeOf i ∧ ∀ j, j ≠ i → (A.fillNode i).h j = A.h j := by
  have hs0 := hs
  cases hs with
  | node hin g0 g1 _ =>
    rw [show A.nodeOf i = A.h i from ite_eq_right g0, show A.fillNode i = A from ite_eq_right g0]
    exact ⟨Kp.refl hA 0 bt', g1, rfl, fun _ _ => rfl⟩
  | rcd hin g0 _ _ hr =>
    have en : A.nodeOf i = A.rh (A.p i) := ite_eq_left g0
    rw [en] at h0
    rw [en, show A.fillNode i = A.setH i (A.rh (A.p i)) from ite_eq_left g0]
    have hd : st.decodeE (A.rh (A.p i)) = some X := by
      cases hr with
      | mk _ _ _ _ _ _ _ g7 => exact g7 h0
    have hl := (dec_bounds hwf hd).2
    exact ⟨Kp.ofKeep (hA.setH _ _) (Nat.le_refl _) (fun _ _ => Keep.forceSlot hA hin hl h0 hd (fun _ _ Y hY => hY.det (relOK_link env d) hs0) _) (fun _ _ _ _ _ => rfl),
      hd, by rw [Area.h_setH hA hin hl, ite_eq_left rfl], fun j hj => by rw [Area.h_setH hA hin hl, ite_eq_right (Ne.symm hj)]⟩

/-- **The hash of a state** changes nothing that stands; where it is a number, every argument's slot holds its node, and each of them resolves. -/
theorem askHash_spec (hwf : st.WF) (a bt' : Nat) {Xs : List Expr} : ∀ (k : Nat) {A : Area} (x : BitVec 64), A.Wf → k ≤ Xs.length →
    (∀ j (hj : j < Xs.length), j < k → SlotR (GdL d) (LvE env) st A lo bt hi (a + j) Xs[j]) →
    Kp env d st A 0 bt' st (askHash st A a k x).1 ∧ (∀ i, a + k ≤ i → (askHash st A a k x).1.h i = A.h i) ∧
      ∀ y, (askHash st A a k x).2 = some y → ∀ j (hj : j < Xs.length), j < k → st.decodeE ((askHash st A a k x).1.h (a + j)) = some Xs[j] ∧
        st.resBit ((askHash st A a k x).1.h (a + j)) = true
  | 0, A, x, hA, _, _ => ⟨Kp.refl hA 0 bt', fun _ _ => rfl, fun _ _ j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, A, x, hA, hk, hs => by
    unfold askHash
    by_cases h0 : A.nodeOf (a + k) = 0
    · rw [ite_eq_left h0]
      exact ⟨Kp.refl hA 0 bt', fun _ _ => rfl, fun _ h => nomatch h⟩
    rw [ite_eq_right h0]
    obtain ⟨k1, g1, g2, g3⟩ := fillNode_spec hwf hA (hs k (by lia) (Nat.lt_succ_self k)) h0 bt'
    by_cases hb : st.resBit (A.nodeOf (a + k)) = true
    · rw [ite_eq_left hb]
      obtain ⟨r1, r2, r3⟩ := askHash_spec hwf a bt' k ((x + BitVec.ofNat 64 (A.nodeOf (a + k))) * askMul) k1.wf (by lia) fun j hj hjk =>
        k1.slot (Nat.zero_le _) (Nat.zero_le _) (hs j hj (by lia))
      refine ⟨k1.trans r1, fun i hi => ?_, fun y hy j hj hjk => ?_⟩
      · rw [r2 i (by lia), g3 i (by lia)]
      · by_cases h : j < k
        · exact r3 y hy j hj h
        · obtain rfl : j = k := by lia
          rw [r2 (a + j) (Nat.le_refl _), g2]
          exact ⟨g1, hb⟩
    · rw [ite_eq_right hb]
      exact ⟨k1, fun i hi => g3 i (by lia), fun _ h => nomatch h⟩

theorem decodeList_cons {st : Store} {x : Handle} {xs : List Handle} {X : Expr} {Xs : List Expr} (h : st.decodeE x = some X) (hs : st.decodeList xs = some Xs) :
    st.decodeList (x :: xs) = some (X :: Xs) := by
  unfold Store.decodeList at hs ⊢
  simp [List.mapM_cons, h, hs]

/-- The nodes of `n` slots decode to what the slots stand for. -/
theorem decode_nodesUp : ∀ {Xs : List Expr} {a : Nat}, (∀ j (hj : j < Xs.length), st.decodeE (A.h (a + j)) = some Xs[j]) →
    st.decodeList (A.nodesUp a Xs.length) = some Xs
  | [], _, _ => rfl
  | X :: Xs, a, h => by
    have e : A.nodesUp a (X :: Xs).length = A.h a :: A.nodesUp (a + 1) Xs.length := by
      unfold Area.nodesUp
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg _ (List.map_congr_left fun j _ => congrArg A.h (by show a + (j + 1) = a + 1 + j; lia))
    rw [e]
    refine decodeList_cons (h 0 (Nat.succ_pos _)) (decode_nodesUp fun j hj => ?_)
    have := h (j + 1) (Nat.succ_lt_succ hj)
    rwa [show a + (j + 1) = a + 1 + j by lia] at this

end Slots

/-- An application resolves where its parts do. -/
theorem resT_mkAppN {P : Env} : ∀ {Xs : List Expr} {F : Expr}, ResT P F → (∀ x ∈ Xs, ResT P x) → ResT P (Expr.mkAppN F Xs)
  | [], _, h, _ => h
  | X :: Xs, F, h, hx => resT_mkAppN (Xs := Xs) (F := .app F X) (by
      have h1 := hx X (by simp)
      simp only [ResT, resolves] at h h1 ⊢
      simp [h, h1]) fun x hm => hx x (List.mem_cons_of_mem _ hm)

/-! ## The term under way and the state -/

section Met

variable {P env : Env} {st : Store} {d k : Nat} {E X V : Expr}

/-- **The run from `E` to the state `X`, as a record says it.** -/
theorem met_says (hx : ConLecheX86.Link.Kept.EnvExtT P env) (hE : ResT P E) (hX : ResT P X) (h : LUp .verified false env d k X E) : AskSays P d E X :=
  (AskSays.env hx hE hX).mpr fun n w hw => (h n w).mpr (loop_mono (Nat.le_add_right n k) hw)

/-- **The state's answer is the answer of the term under way**, and that term is counted if the state is. -/
theorem met_hit (henv : EnvWF env) (hwf : st.WF) {e : Handle} (hwE : E.WScoped d) (hwX : X.WScoped d) (hk : k ≤ hitRounds) (h : LUp .verified false env d k X E)
    (hc : Counted (ResT P) env false st X) (hV : ConLeche.whnf .verified false env d X = .ok V) (he : st.decodeE e = some E) (hr : ResT P E) :
    ConLeche.whnf .verified false env d E = .ok V ∧ SlotCount P env false st .whnf E := by
  have hE := hc.hit henv hwE hwX hk (fun n w hw => (h n w).mp hw) (StandsU.here he hr)
  rw [whnf_unfold] at hV ⊢
  exact ⟨hE.whnf henv hwf hwE.to_wscopedB ((h _ _).mp hV), fun _ _ => hE.mono fun _ h _ => h⟩

end Met

theorem askTerm_spec {w : WmP} {q : LkP} {σ : RState} {s : MS} {X : Expr} (h : Lk w q .disp s σ) (h1 : s.mode ≠ 1)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid X) :
    ∃ e, askTerm s σ = .ok (e, σ) ∧ (e ≠ 0 → ∃ E k, σ.store.decodeE e = some E ∧ E.WScoped w.d ∧ k ≤ hitRounds ∧ LUp .verified w.eager q.env w.d k X E ∧
      ∀ (t : Handle) (a : Nat) (V : Expr), ConLeche.whnf .verified w.eager q.env w.d E = .ok V → SlotCount q.P q.env w.eager σ.store .whnf E →
        Ended w q σ.store { s with t := t, a := a } V) := by
  unfold askTerm
  by_cases h0 : s.mode = 0
  · refine ⟨s.e0, by rw [ite_eq_left h0]; rfl, fun he => ?_⟩
    obtain ⟨g1, g2⟩ := h.first rfl he
    rw [h0] at hP
    obtain ⟨hcc, k, g3, g4, -⟩ := hP.mode0
    exact ⟨q.X0, k, g1, h.x0 hcc, by lia, g3, fun _ _ V hV hc => .inl ⟨h0, hcc, hV, hc⟩⟩
  · obtain ⟨S, x, i, SN, Sx, Xs, k, hp⟩ := hP.pop (by lia)
    refine ⟨x, ?_, fun _ => ⟨Sx, k, hp.x, hp.good.1.scope, by have := hp.cnt; lia, hp.run, fun _ _ V hV hc => .inr (.inr ⟨by show 1 < s.mode; lia, S, x, i, SN, Sx, Xs, ?_, hV, hc⟩)⟩⟩
    · rw [ite_eq_right h0, runBind (frameK_run hp.view)]; rfl
    · obtain ⟨hw⟩ := hp
      exact { hw with }

/-! ## The kept value -/

/-- **What stands at a constant with a kept value `v`**: no number of an operation, its record by the link, `v` closed. -/
structure KeptAt (w : WmP) (σ : RState) (t n v : Handle) : Prop where
  num : w.C.num n ≤ 8
  val : σ.constVal.get? t = some v
  link : ¬ (w.fe.base.findH σ.store n).isNone = true
  lbr : σ.store.lbr v = 0

/-- **The kept value is the next head**, one unfolding paid. -/
theorem rKept_goes {w : WmP} {q : LkP} {σ : RState} {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {n us v : Handle}
    (h : Lk w q .disp s σ) (hv : σ.store.viewE? s.t = some (.const n us)) (hK : KeptAt w σ s.t n v) : Goes w q σ (rKept s v) := by
  subst hqP; subst hqE
  obtain ⟨-, X, hH, hPr⟩ := h.disp
  obtain ⟨N, US, Xs, ht, hN, hUS, hA, hX⟩ := hH.const hv
  obtain ⟨hq, hkv, hfd, h0⟩ := hK
  obtain ⟨N', US', cv, val, hint, g1, -, g2, g3, -⟩ := h.kok.constVal s.t v hkv
  rw [ht] at g1; cases g1
  have hl := hF.cvLen h.kok hkv ht g2
  have hfP : q.P.find? N = some (.defnInfo cv val hint) := by
    cases hc : w.fe.base.findH σ.store n with
    | none => rw [hc] at hfd; exact absurd rfl hfd
    | some c =>
      obtain ⟨ci, -, r1, -, r2⟩ := link_rec hF h.kok hN hc
      rw [g2] at r1; rw [r2, ← r1]
  unfold rKept
  refine Goes.ite (fun hu => Goes.pure ?_) fun hu => Goes.pure ?_
  · exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨hu, ⟨N, US, cv, val, hint, ht, g2⟩, X, hH, hPr⟩
  · have h1 : s.mode ≠ 1 := fun h1 => hu (h.core h1).1
    have hP' : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n ({ s with u := s.u - 1 } : MS).paid
        (Expr.mkAppN (val.instantiateLevelParams cv.levelParams US) Xs) := by
      rw [paid_u hu, hX] at hPr
      exact delta_prog g2 hl h1 (natOp_none hF h.kok hN (.inl hq) (natk_defn hF.natk hfP)) hPr
    have hb : Lk w q .hand { s with u := s.u - 1 } σ :=
      h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr.less (by unfold MS.paid; dsimp only; lia)⟩ (fun h1' => absurd h1' h1)
    exact headNode hb hP' hA rfl g3 (gd0_of_lbr h.kok.wf g3 (value_ws hF.envwf g2 US w.d) h0)

/-! ## The states met before -/

theorem askAt_goes {w : WmP} {q : LkP} {σ : RState} {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {n us v e : Handle}
    (h : Lk w q .disp s σ) (hv : σ.store.viewE? s.t = some (.const n us)) (hK : KeptAt w σ s.t n v) (hon : askOn w s = true) (hterm : askTerm s σ = .ok (e, σ))
    (he0 : e ≠ 0) (hre : σ.store.resBit e = true)
    (hargs : ∀ {As : List Expr}, ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a As → ∀ j (hj : j < As.length),
      σ.store.decodeE (s.A.h (s.a + j)) = some As[j] ∧ σ.store.resBit (s.A.h (s.a + j)) = true) (i : Nat) : Goes w q σ (rAskAt w s v e i) := by
  subst hqP; subst hqE
  unfold askOn at hon
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hon
  obtain ⟨⟨heag, hovl⟩, -, -, -, h1⟩ := hon
  obtain ⟨-, X, hH, hPr⟩ := h.disp
  obtain ⟨N, US, Xs, ht, hN, hUS, hA, hX⟩ := hH.const hv
  obtain ⟨e', hterm', hknown⟩ := askTerm_spec h h1 hPr
  rw [hterm] at hterm'; cases hterm'
  obtain ⟨E, k, g1, g2, g3, g4, g5⟩ := hknown he0
  rw [heag] at g4
  have hwf := h.kok.wf
  have hlen : s.sb - s.a = Xs.length := by have := hA.slots.1; lia
  have hdA : σ.store.decodeList (s.A.nodesUp s.a (s.sb - s.a)) = some Xs := by rw [hlen]; exact decode_nodesUp fun j hj => (hargs hA j hj).1
  have hrE : ResT q.P E := h.kok.toKOK.res_of_bit hre g1
  have hwX : X.WScoped w.d := by
    rw [hX]
    exact Expr.WScoped.mkAppN (by simp only [Expr.WScoped]) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact ((hA.slots.2 j hj).good (gdInst_link w.d)).1.scope
  have hrX : ResT q.P X := by
    obtain ⟨N', US', cv, val, hint, r1, r2, -⟩ := h.kok.constVal s.t v hK.val
    rw [ht] at r1; cases r1
    rw [hX]
    exact resT_mkAppN r2 fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact h.kok.toKOK.res_of_bit (hargs hA j hj).2 (hargs hA j hj).1
  have new : Goes w q σ (do
      putAsk i ⟨s.t, e, s.A.nodesUp s.a (s.sb - s.a)⟩
      rKept s v) := by
    have hk' : KOKL q.P q.env w.fe { σ with hm := { σ.hm with ask := σ.hm.ask.insert i ⟨s.t, e, s.A.nodesUp s.a (s.sb - s.a)⟩ } } :=
      h.kok.askPut i (.here g1 ht hdA g2 (by rw [← hX]; exact hwX) hrE (by rw [← hX]; exact hrX) (by rw [← hX]; exact met_says h.kok.ext hrE hrX g4))
    intro l' s' σ' hr
    rw [runBind (show putAsk i _ σ = .ok ((), { σ with hm := { σ.hm with ask := σ.hm.ask.insert i ⟨s.t, e, s.A.nodesUp s.a (s.sb - s.a)⟩ } }) from rfl)] at hr
    exact rKept_goes (σ := { σ with hm := { σ.hm with ask := σ.hm.ask.insert i ⟨s.t, e, s.A.nodesUp s.a (s.sb - s.a)⟩ } }) hF rfl rfl
      (h.next hk' (Store.Ext.refl _) h.wf h.sb h.a h.e h.at') hv ⟨hK.num, hK.val, hK.link, hK.lbr⟩ l' s' σ' hr
  have kept := rKept_goes hF rfl rfl h hv hK
  unfold rAskAt
  dsimp only
  refine Goes.run (show (get : RM RState) σ = .ok (σ, σ) from rfl) ?_
  cases hq : σ.hm.ask.get? i with
  | none => exact new
  | some q' =>
    dsimp only
    refine Goes.ite (fun hsame => Goes.ite (fun _ => kept) fun _ => ?_) fun _ => new
    have hpr := probeU_run w.fe w.eager .whnf q'.e σ
    cases hp : probeVal w.fe w.eager .whnf q'.e σ with
    | none => rw [hp] at hpr; exact Goes.run (askGot_none hpr) new
    | some r =>
      rw [hp] at hpr
      refine Goes.runAsked (askGot_some hpr) ?_
      have hr : (σ.plain.get .whnf).get? q'.e = some r := by
        unfold probeVal at hp
        rw [heag, hovl] at hp
        cases hg : ((σ.memos false).get .whnf).get? q'.e with
        | none => rw [hg] at hp; exact nomatch hp
        | some r' => rw [hg] at hp; cases hp; exact hg
      obtain ⟨-, c1, V, c2, c3, c4⟩ := h.kok.toKOK.askHit hF.envwf hq hr (by rw [hsame.1]; exact ht) (by rw [hsame.2]; exact hdA) (by rw [← hX]; exact hwX)
      rw [← hX] at c1 c4
      obtain ⟨e1, e2⟩ := met_hit hF.envwf hwf g2 hwX g3 g4 c1 c4 g1 hrE
      rw [← heag] at e1 e2
      exact Goes.pure (h.next (σ₁ := σ.asked) h.kok.asked (Store.Ext.refl _) h.wf h.sb (Nat.le_refl _) h.e ⟨V, ⟨V, [], c2, c3, .nil, rfl⟩, g5 r s.sb V e1 e2⟩)

/-- **Has this state been met before?** -/
theorem ask_goes {w : WmP} {q : LkP} {σ : RState} {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {n us v : Handle}
    (h : Lk w q .disp s σ) (hv : σ.store.viewE? s.t = some (.const n us)) (hK : KeptAt w σ s.t n v) (hon : askOn w s = true) : Goes w q σ (rAsk w s v) := by
  subst hqP; subst hqE
  obtain ⟨-, X, hH, hPr⟩ := h.disp
  obtain ⟨N, US, Xs, ht, -, -, hA, hX⟩ := hH.const hv
  have hlen : s.sb - s.a = Xs.length := by have := hA.slots.1; lia
  unfold rAsk
  refine Goes.run (show (get : RM RState) σ = .ok (σ, σ) from rfl) ?_
  dsimp only
  obtain ⟨k1, -, k3⟩ := askHash_spec (env := q.env) (d := w.d) h.kok.wf s.a (placeLo s.mode) (Xs := Xs) (s.sb - s.a) (BitVec.ofNat 64 s.t) h.wf (Nat.le_of_eq hlen)
    fun j hj _ => hA.slots.2 j hj
  generalize askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = r at k1 k3 ⊢
  obtain ⟨A, o⟩ := r
  dsimp only at k1 k3 ⊢
  have h' : Lk w q .disp { s with A := A } σ := h.next h.kok (Store.Ext.refl _) k1.wf h.sb h.a h.e ⟨X, hH.keep k1 (Nat.zero_le _) (Nat.zero_le _), hPr.keep k1 (Nat.zero_le _)⟩
  have kept := rKept_goes (s := { s with A := A }) hF rfl rfl h' hv hK
  cases o with
  | none => exact kept
  | some x =>
    dsimp only
    refine Goes.ite (fun _ => kept) fun _ => ?_
    have h1 : s.mode ≠ 1 := by
      unfold askOn at hon
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hon
      exact hon.2.2.2.2
    obtain ⟨-, X', -, hPr'⟩ := h'.disp
    obtain ⟨e, he, -⟩ := askTerm_spec h' h1 hPr'
    refine Goes.run he (Goes.ite (fun _ => kept) fun he0 => Goes.ite (fun _ => kept) fun hre => ?_)
    refine askAt_goes hF rfl rfl h' hv hK hon he he0 (by simpa using hre) (fun {As} hA' j hj => ?_) _
    obtain rfl : As = Xs := hA'.det (relOK_link q.env w.d) (k1.args (Nat.zero_le _) (Nat.zero_le _) hA)
    exact k3 x rfl j hj (by lia)

/-! ## The constant -/

variable {w : WmP} {q : LkP} {σ : RState}

/-- **R4: a constant.** -/
theorem const_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {n us : Handle} (h : Lk w q .disp s σ)
    (hv : σ.store.viewE? s.t = some (.const n us)) : Goes w q σ (rConst w s n) := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  have hh := hand_lk h
  obtain ⟨-, X, hH, hPr⟩ := h.disp
  obtain ⟨N, US, Xs, ht, hN, hUS, hA, hX⟩ := hH.const hv
  have clink : NatQ w q σ.store s X → Lk w q .clink s σ := fun hq =>
    h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨⟨n, us, hv⟩, (fun hh => nomatch hh), X, hH, hPr, hq⟩
  have clink' : (w.C.num n ≤ 8 ∨ 24 < w.C.num n) → Lk w q .clink s σ := fun hq => clink fun N' US' ht' h0 => by
    rw [ht] at ht'; cases ht'
    rw [hX]; exact natOp_none hF h.kok hN hq h0
  unfold rConst
  dsimp only
  refine Goes.ite (fun hq => ?_) fun hq => Goes.ite (fun hq' => Goes.pure (clink' (.inr hq'))) fun hq' => ?_
  ·
    unfold rCval
    refine Goes.run (keptVal_run s.t σ) ?_
    cases hkv : σ.constVal.get? s.t with
    | none => exact Goes.pure (clink' (.inl hq))
    | some v =>
      dsimp only
      refine Goes.run (linkC_at w.fe n σ) (Goes.ite (fun _ => Goes.pure hh) fun hfd => ?_)
      refine Goes.run (lbrM_at v σ) (Goes.ite (fun _ => Goes.pure hh) fun h0 => ?_)
      exact Goes.ite (fun hon => ask_goes hF rfl rfl h hv ⟨hq, hkv, hfd, by simpa using h0⟩ hon) fun _ => rKept_goes hF rfl rfl h hv ⟨hq, hkv, hfd, by simpa using h0⟩
  ·
    unfold rNat
    have hAl := hA.slots.1
    refine Goes.ite (fun h3 => Goes.pure (clink fun N' US' ht' h0 => ?_)) fun _ => Goes.ite (fun _ => Goes.pure hh) fun _ =>
      Goes.ite (fun _ => Goes.pure hh) fun hq2 => Goes.ite (fun _ => Goes.pure hh) fun hm => ?_
    · rw [ht] at ht'; cases ht'
      rw [hX]; exact reduceNat_args (fun hh => by lia) (fun hh => by lia)
    have hm0 : s.mode = 0 := by simpa using hm
    obtain ⟨A₀, B₀, rfl⟩ : ∃ A₀ B₀, Xs = [A₀, B₀] := by
      match Xs, hAl with
      | [A₀, B₀], _ => exact ⟨A₀, B₀, rfl⟩
      | [], h => simp at h; lia
      | [a₁], h => simp at h; lia
      | a₁ :: a₂ :: a₃ :: rs, h => simp at h; lia
    have hs0 := hA.slots.2 0 (by simp)
    have hs1 := hA.slots.2 1 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hs0 hs1
    have hgA := (hs0.good (gdInst_link w.d)).1
    have hgB := (hs1.good (gdInst_link w.d)).1
    refine Goes.bind (hF.force h.kok h.wf hs0) fun x σ₁ hk₁ hx₁ ⟨x1, _, _, k₁⟩ => ?_
    have hs1' := k₁.slot (Nat.zero_le _) (Nat.zero_le _) hs1
    refine Goes.bind (hF.force hk₁ k₁.wf hs1') fun y σ₂ hk₂ hx₂ ⟨y1, _, _, k₂⟩ => ?_
    have k₁₂ := k₁.trans k₂
    have hx₁₂ := hx₁.trans hx₂
    have hop : (natBinOpOfH? w.fe n).isSome = true := hF.numOp (by lia) (by lia)
    refine Goes.give ?_
    refine Goes.bind (natTwoH_runs (s₀ := gvS σ₂) (C := N) (US := US) (A := A₀) (B := B₀) hF.knot hk₂.gv (by rw [gvS_store]; exact viewE_grow hx₁₂ hv) (by rw [gvS_store]; exact decodeE_ext hx₁₂ ht)
        (by rw [gvS_store]; exact decodeE_ext hx₂ x1) (by rw [gvS_store]; exact y1) hgA.scope hgB.scope hop)
      fun o σ₃ hk₃ hx₃ ⟨o', ho', hos⟩ => ?_
    rw [gvS_store] at hx₃
    have k₁₃ := k₁₂.trans (Kp.ofExt (bt := placeLo s.mode) (b := 0) k₂.wf hx₃)
    have hx₁₃ := hx₁₂.trans hx₃
    have hterm : Expr.mkAppN (.const N US) [A₀, B₀] = .app (.app (.const N US) A₀) B₀ := rfl
    have hP3 := hPr.keep k₁₃ (Nat.zero_le _)
    refine Goes.take ?_
    cases o with
    | none =>
      obtain rfl := hos
      refine Goes.pure (Lk.tk ?_)
      have dx := decodeE_ext (hx₂.trans hx₃) x1
      have dy := decodeE_ext hx₃ y1
      have hsb := h.sb
      have hab : s.sb = s.a + 2 := by have : s.a + 2 = s.sb := by simpa using hAl
                                      lia
      obtain ⟨t1, t2, t3, t4⟩ := s.twoArgs_facts k₂.wf (by lia) (dec_bounds hk₃.wf dx).2 (dec_bounds hk₃.wf dy).2
      have ht3 := decodeE_ext hx₁₃ ht
      have hH' : HeadAt q.env w.d σ₃.store s.sb 0 { s with A := s.twoArgs y.2 x.1 y.1 } X := by
        refine ⟨.const N US, ⟨.const N US, [], [A₀, B₀]⟩, ht3, ?_, .refl _, ⟨.const, trivial⟩, .nil, .cons (show s.a < s.sb by lia) ?_ (.cons (show s.a + 1 < s.sb by lia) ?_ ?_), ?_⟩
        · show σ₃.store.lbr s.t < satLbr
          exact (noSat_iff hk₃.wf ht3).mpr trivial
        · exact .node (by show s.a < Area.nSlots; lia) (by rw [t3]; exact (dec_bounds hk₃.wf dx).1) (by rw [t3]; exact dx) (hs0.good (gdInst_link w.d))
        · exact .node (by show s.a + 1 < Area.nSlots; lia) (by rw [t4]; exact (dec_bounds hk₃.wf dy).1) (by rw [t4]; exact dy) (hs1.good (gdInst_link w.d))
        · show ArgsR _ _ _ _ _ _ _ s.sb (s.a + 1 + 1) []
          rw [show s.a + 1 + 1 = s.sb by lia]; exact .nil
        · rw [hX]; simp [TState.term, Expr.instantiateList]
      have hP3' : Prog q.env w.eager w.d w.rank q.cc q.X0 σ₃.store (s.twoArgs y.2 x.1 y.1) s.mode s.sb s.n s.paid X := by
        rw [hm0] at hP3 ⊢
        obtain ⟨c1, k, c2, c3, c4⟩ := hP3.mode0
        exact .whnf c1 c2 c3 c4
      refine h.next hk₃ hx₁₃ t1 h.sb h.a h.e ⟨⟨n, us, viewE_grow hx₁₃ hv⟩, (fun hh => nomatch hh), X, hH', hP3',
        fun N' US' ht' h0 => ?_⟩
      have : σ₃.store.decodeE s.t = some (.const N' US') := ht'
      rw [decodeE_ext hx₁₃ ht] at this; cases this
      rw [hX, hterm]; exact ho'
    | some v =>
      obtain ⟨V₂, hV₂, rfl, hwV₂⟩ := hos
      refine Goes.bind (runs_of_step (isLitH_spec (s₀ := tkS σ₃) hk₃.tk (by rw [tkS_store]; exact hV₂))) fun b σ₄ hk₄ hx₄ hb => ?_
      subst hb
      rw [tkS_store] at hx₄
      have hx₁₄ := hx₁₃.trans hx₄
      have k₁₄ := k₁₃.trans (Kp.ofExt (bt := placeLo s.mode) (b := 0) k₁₃.wf hx₄)
      have hP4 := hPr.keep k₁₄ (Nat.zero_le _)
      obtain ⟨hop', hopn⟩ : ∃ op, NatBinOp.ofName? N = some op := by
        rw [natBinOpOfH_eq h.kok.toKOK hN] at hop; exact Option.isSome_iff_exists.mp hop
      have hmem : N ∈ natBinNames := by
        rw [ofName_some hopn]; cases hop' <;> simp [NatBinOp.name, natBinNames]
      have hwc : whnfCore .verified w.eager q.env w.d X false = .ok X := by
        rw [hX]; exact whnfCore_const _ (fun _ _ _ _ _ => hF.opRec hmem)
      have hrn : reduceNat (pureFns .verified w.eager q.env) q.env w.d X = .ok (some V₂) := by rw [hX, hterm]; exact ho'
      rw [hm0] at hP4
      refine Goes.ite (fun hb => Goes.pure ?_) fun hb => Goes.pure ?_
      · refine h.next hk₄ hx₁₄ k₁₄.wf h.sb h.a h.e ⟨V₂, decodeE_ext hx₄ hV₂, hwV₂, ?_⟩
        obtain ⟨hcc, k, g1, g2, -⟩ := hP4.mode0
        unfold Res
        rw [hcc]
        exact whnf_of_ends hF.envwf (h.x0 hcc) g1 (by have := paid_pos s; lia) (Ends.lit hwc hrn hb)
      · refine h.next hk₄ hx₁₄ k₁₄.wf h.sb h.a h.e ⟨hm0, V₂, decodeE_ext hx₄ hV₂, hwV₂, ?_⟩
        exact (hP4.less (m' := 0 + 1) (paid_pos s)).round (by decide) (LUp.nat hwc hrn (by simpa using hb))

end ConLecheX86.Link.Head
