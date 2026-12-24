module

public import ConLecheX86.F2.Models.Head.LinkProj
public import ConLecheX86.M3c.Link.Certs

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

variable {w : WmP} {q : LkP} {σ : RState}

theorem Kp.levels {env : Env} {d : Nat} {st st' : Store} {A : Area} {bt o : Nat} {v : Handle} {T T' : Expr} (hw : A.Wf) (hx : st.Ext st') (hm : A.Made o)
    (hbt : bt ≤ o) (h1 : st.decodeE (A.rt o) = some T) (h2 : LvR st env (A.rl o) T T') (hv : st'.decodeE v = some T') (hs : st'.lbr v < satLbr) (hv32 : v < 2 ^ 32) :
    Kp env d st A 0 bt st' ((A.setR o 0 v).setR o 3 0) := by
  have hR := relOK_link env d
  have hle : o ≤ Area.recHi := by have := hm.hi; have := hw.hi; omega
  have w1 := hw.setR o 0 v
  have key : ∀ o' k, Area.recLo ≤ o' → o' % 16 = 0 → k < 4 → ((A.setR o 0 v).setR o 3 0).r o' k = if o = o' ∧ 3 = k then 0 else if o = o' ∧ 0 = k then v else A.r o' k := by
    intro o' k g1 g2 g3
    rw [Area.r_setR w1 hm.lo hle hm.al g1 g2 (by omega) g3 (by decide), Area.r_setR hw hm.lo hle hm.al g1 g2 (by omega) g3 hv32]
  have mk : ∀ {lo bt' o1 e : Nat} {T1 T1' : Expr} {V : List Expr}, A.Made o1 → st.decodeE (A.rt o1) = some T1 → st.lbr (A.rt o1) < satLbr →
      LvR st env (A.rl o1) T1 T1' → A.rtop o1 = Area.off e → GdL d V.length T1' → (A.rh o1 ≠ 0 → st.decodeE (A.rh o1) = some (T1'.instantiateList V)) →
      EnvR (GdL d) (LvE env) st' ((A.setR o 0 v).setR o 3 0) lo bt' o1 e V →
      RecR (GdL d) (LvE env) st' ((A.setR o 0 v).setR o 3 0) lo bt' o1 (T1'.instantiateList V) := by
    intro lo bt' o1 e T1 T1' V hm1 g1 gs g2 g3 hg hb ih
    have k0 : ((A.setR o 0 v).setR o 3 0).rt o1 = if o = o1 then v else A.rt o1 := by
      unfold Area.rt; rw [key o1 0 hm1.lo hm1.al (by omega)]; simp
    have k1 : ((A.setR o 0 v).setR o 3 0).rtop o1 = A.rtop o1 := by unfold Area.rtop; rw [key o1 1 hm1.lo hm1.al (by omega)]; simp
    have k2 : ((A.setR o 0 v).setR o 3 0).rh o1 = A.rh o1 := by unfold Area.rh; rw [key o1 2 hm1.lo hm1.al (by omega)]; simp
    have k3 : ((A.setR o 0 v).setR o 3 0).rl o1 = if o = o1 then 0 else A.rl o1 := by
      unfold Area.rl; rw [key o1 3 hm1.lo hm1.al (by omega)]; simp
    have hb' : ((A.setR o 0 v).setR o 3 0).rh o1 ≠ 0 → st'.decodeE (((A.setR o 0 v).setR o 3 0).rh o1) = some (T1'.instantiateList V) := by
      rw [k2]; exact fun h0 => decodeE_ext hx (hb h0)
    have hmade : ((A.setR o 0 v).setR o 3 0).Made o1 := ⟨hm1.lo, hm1.hi, hm1.al⟩
    by_cases ho : o = o1
    · subst ho
      rw [ite_eq_left rfl] at k0 k3
      obtain rfl : T1 = T := Option.some.inj (g1.symm.trans h1)
      obtain rfl : T1' = T' := hR.det g2 h2
      exact .mk (T := T1') hmade (by rw [k0]; exact hv) (by rw [k0]; exact hs) (by rw [k3]; exact .inl ⟨rfl, rfl⟩) (by rw [k1]; exact g3) ih hg hb'
    · rw [ite_eq_right ho] at k0 k3
      exact .mk (T := T1) hmade (by rw [k0]; exact decodeE_ext hx g1) (by rw [k0, lbr_ext hx g1]; exact gs) (by rw [k3]; exact hR.ext _ _ _ _ _ hx g2)
        (by rw [k1]; exact g3) ih hg hb'
  have eh : ∀ i, ((A.setR o 0 v).setR o 3 0).h i = A.h i := fun _ => rfl
  have ep : ∀ i, ((A.setR o 0 v).setR o 3 0).p i = A.p i := fun _ => rfl
  refine ⟨w1.setR o 3 0, Nat.le_refl _, hx, fun h => ⟨h.lo, h.hi, h.al⟩, fun {lo bt' hi i X} _ _ h => ?_, fun o' k g1 g3 g4 => ?_⟩
  · exact SlotR.rec (motive_1 := fun hi i X _ => SlotR (GdL d) (LvE env) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi i X)
      (motive_2 := fun q X _ => RecR (GdL d) (LvE env) st' ((A.setR o 0 v).setR o 3 0) lo bt' q X)
      (motive_3 := fun hi e V _ => EnvR (GdL d) (LvE env) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi e V)
      (fun hn h0 h1 hg => .node hn (by rw [eh]; exact h0) (by rw [eh]; exact decodeE_ext hx h1) hg)
      (fun hn h0 hq hp hr ih => .rcd hn (by rw [eh]; exact h0) (by rw [ep]; exact hq) (by rw [ep]; exact hp) (by rw [ep]; exact ih))
      (fun hm h1 h0 h2 h3 _ hg hb ih => mk hm h1 h0 h2 h3 hg hb ih) .nil
      (fun he hl _ _ ih ihE => .cons he hl ih ihE) h
  · rw [key o' k g1.lo g1.al g4, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **A term under an environment stands for `Z`.** -/
def ValAt (env : Env) (d : Nat) (st : Store) (A : Area) (lo bt hi : Nat) (t : Handle) (e : Nat) (Z : Expr) : Prop :=
  Area.off e < 2 ^ 32 ∧ ∃ T V, st.decodeE t = some T ∧ GdL d V.length T ∧ EnvR (GdL d) (LvE env) st A lo bt hi e V ∧ Z = T.instantiateList V

theorem ValAt.keep {env : Env} {d : Nat} {st st' : Store} {A A' : Area} {lo bt hi bt' e : Nat} {t : Handle} {Z : Expr} (h : ValAt env d st A lo bt hi t e Z)
    (k : Kp env d st A 0 bt' st' A') : ValAt env d st' A' lo bt hi t e Z := by
  obtain ⟨h0, T, V, h1, h2, h3, h4⟩ := h
  exact ⟨h0, T, V, decodeE_ext k.ext h1, h2, k.envs (Nat.zero_le _) h3, h4⟩

theorem ValAt.node {env : Env} {d : Nat} {st : Store} {A : Area} {lo bt hi e : Nat} {t : Handle} {Z : Expr} (he : Area.off e < 2 ^ 32) (hd : st.decodeE t = some Z)
    (hg : GdL d 0 Z) : ValAt env d st A lo bt hi t e Z := ⟨he, Z, [], hd, hg, .nil, (hg.closed []).symm⟩

/-- **The structure followed through the slots.** -/
theorem followVar_runs {P env : Env} (hF : FnsLink P env w) (s₀ : Handle) (e₀ : Nat) : ∀ (A : Area) (x : Handle) (e : Nat) (σ : RState) (v : Area × Handle × Nat × Bool) (σ' : RState),
    followVar w A s₀ e₀ x e σ = .ok (v, σ') → ∀ (lo bt hi : Nat) (Z : Expr), KOKL P env w.fe σ → A.Wf → ValAt env w.d σ.store A lo bt hi s₀ e₀ Z →
      ValAt env w.d σ.store A lo bt hi x e Z →
      KOKL P env w.fe σ' ∧ Kp env w.d σ.store A 0 bt σ'.store v.1 ∧ v.1.nx = A.nx ∧ ValAt env w.d σ'.store v.1 lo bt hi v.2.1 v.2.2.1 Z ∧
        (v.2.2.2 = true → σ'.store.decodeE v.2.1 = some Z ∧ GdL w.d 0 Z) := by
  have hR := relOK_link env w.d
  refine followVar.fixpoint_induct w s₀ e₀ (fun f => ∀ (A : Area) (x : Handle) (e : Nat) (σ : RState) (v : Area × Handle × Nat × Bool) (σ' : RState),
    f A x e σ = .ok (v, σ') → ∀ (lo bt hi : Nat) (Z : Expr), KOKL P env w.fe σ → A.Wf → ValAt env w.d σ.store A lo bt hi s₀ e₀ Z →
      ValAt env w.d σ.store A lo bt hi x e Z →
      KOKL P env w.fe σ' ∧ Kp env w.d σ.store A 0 bt σ'.store v.1 ∧ v.1.nx = A.nx ∧ ValAt env w.d σ'.store v.1 lo bt hi v.2.1 v.2.2.1 Z ∧
        (v.2.2.2 = true → σ'.store.decodeE v.2.1 = some Z ∧ GdL w.d 0 Z)) (RM.admissible_runs3 _) ?_
  intro f ih A x e σ v σ' hr lo bt hi Z hk hw h0 hx
  dsimp only at hr
  obtain ⟨he, T, V, g1, g2, g3, g4⟩ := id hx
  obtain ⟨vx, hvx⟩ := rd_view_some g1
  rw [runBind (view_run hvx)] at hr
  have same : ∀ {y : Handle} {e₁ : Nat} {b : Bool}, ValAt env w.d σ.store A lo bt hi y e₁ Z → (b = true → σ.store.decodeE y = some Z ∧ GdL w.d 0 Z) →
      (pure (A, y, e₁, b) : RM (Area × Handle × Nat × Bool)) σ = .ok (v, σ') →
      KOKL P env w.fe σ' ∧ Kp env w.d σ.store A 0 bt σ'.store v.1 ∧ v.1.nx = A.nx ∧ ValAt env w.d σ'.store v.1 lo bt hi v.2.1 v.2.2.1 Z ∧
        (v.2.2.2 = true → σ'.store.decodeE v.2.1 = some Z ∧ GdL w.d 0 Z) := fun hy hb hr => by
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hk, Kp.refl hw 0 bt, rfl, hy, hb⟩
  cases vx
  case bvar j =>
    obtain rfl : T = .bvar j := rd_shape hvx g1
    have hj : j < V.length := by have := g2.1.bound; simpa [Expr.looseBVarsBounded] using this
    have hVj : V[j]? = some V[j] := List.getElem?_eq_getElem hj
    obtain ⟨-, -, hs⟩ := g3.get hVj
    have hgj := hs.good hR.inst
    have hZ : Z = V[j] := by rw [g4, inst_bvar hVj hgj.1.bound]
    dsimp only at hr
    rw [← hZ] at hs hgj
    cases hs with
    | node _ a0 a1 _ =>
      rw [ite_eq_left a0] at hr
      exact same (.node h0.1 a1 hgj) (fun _ => ⟨a1, hgj⟩) hr
    | rcd _ a0 aq ap hrec =>
      rw [ite_eq_right (by simpa using a0)] at hr
      generalize A.p (e - 1 - j) = o at hr hrec aq ap
      cases hrec with
      | @mk _ e1 T1 T1' W hm b1 bs b2 b3 b4 b5 b6 =>
        have he1 : Area.off (Area.ix (A.rtop o)) < 2 ^ 32 := by rw [b3, Area.ix_off, ← b3]; exact (A.rc.getD _ 0#32).isLt
        by_cases hrh : A.rh o = 0
        · rw [ite_eq_right (by simpa using hrh)] at hr
          by_cases hrl : A.rl o = 0
          · rw [ite_eq_right (by simpa using hrl)] at hr
            rw [hrl] at b2
            obtain rfl := b2.zero
            exact ih _ _ _ _ _ _ hr lo bt hi _ hk hw h0 ⟨he1, T1', W, b1, b5, by rw [b3, Area.ix_off]; exact b4.monoHi (Nat.le_of_lt ap), rfl⟩
          · rw [ite_eq_left hrl] at hr
            obtain ⟨u, σ1, f1, hr⟩ := RM.bind_ok.mp hr
            obtain ⟨hk1, hx1, hu⟩ := hF.lv hk b1 hrl b2 u σ1 f1
            have hu32 := dec_lt hk1.wf hu
            have k : Kp env w.d σ.store A 0 bt σ1.store ((A.setR o 0 u).setR o 3 0) :=
              Kp.levels hw hx1 hm aq b1 b2 hu ((noSat_iff hk1.wf hu).mpr b5.2) hu32
            obtain ⟨c1, c2, c3, c4⟩ := ih _ _ _ _ _ _ hr lo bt hi _ hk1 k.wf (h0.keep k) (h0.keep k)
            exact ⟨c1, k.trans c2, c3, c4⟩
        · rw [ite_eq_left hrh] at hr
          exact same (.node h0.1 (b6 hrh) hgj) (fun _ => ⟨b6 hrh, hgj⟩) hr
  all_goals exact same (b := false) hx (fun h => nomatch h) hr

/-! ## An open projection -/

theorem inst_const_app {N : Name} {US : List Level} {Bs : List Expr} : ∀ {W : List Expr}, (Expr.mkAppN (.const N US) Bs).instantiateList W =
    Expr.mkAppN (.const N US) (Bs.map (·.instantiateList W)) := by
  intro W
  have : ∀ (Bs : List Expr) (H : Expr), (Expr.mkAppN H Bs).instantiateList W = Expr.mkAppN (H.instantiateList W) (Bs.map (·.instantiateList W)) := by
    intro Bs
    induction Bs with
    | nil => intro H; rfl
    | cons b Bs ih =>
      intro H
      show (Expr.mkAppN (.app H b) Bs).instantiateList W = _
      rw [ih]
      simp only [Expr.instantiateList, List.map_cons, Expr.mkAppN]
  rw [this, inst_const]

/-- **Behind the structure** `y`: a constructor's application gives its argument at once; else the projection is built and asked. -/
theorem openRest_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {S y : Handle} {i e' : Nat} {SN : Name} {Sx : Expr}
    {V As : List Expr} (h : Lk w q .disp s σ) (hm : s.mode ≠ 1) (hS : σ.store.decodeN S = some SN) (h1 : σ.store.decodeE s.t = some (.proj SN i Sx))
    (h2 : σ.store.lbr s.t < satLbr) (h4 : GdL w.d V.length (.proj SN i Sx)) (h5 : EnvR (GdL w.d) (LvE env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.e V)
    (h6 : ArgsR (GdL w.d) (LvE env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a As)
    (hP : Prog env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (TState.term ⟨.proj SN i Sx, V, As⟩))
    (hval : ValAt env w.d σ.store s.A s.sb (placeLo s.mode) s.A.nx y e' (Sx.instantiateList V)) : Goes w q σ (rOpenRest w s S i y e') := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  have hh1 : Lk w q .hand s σ := h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e
    ⟨_, (show HeadAt q.env w.d σ.store s.sb 0 s _ from ⟨_, ⟨.proj SN i Sx, V, As⟩, h1, h2, LvR.refl _, h4, h5, h6, rfl⟩).low, hP⟩
  unfold rOpenRest
  dsimp only
  have build : Goes w q σ (do
      let (v, A) ← w.C.inst s.A s.t s.e
      pure (.pk, { s with A := A, t := v })) := by
    refine Goes.bind (hF.inst h.kok h.wf h1 h2 h5 h4) fun v σ₂ hk₂ hx₂ ⟨v1, _, k₂⟩ => Goes.pure ?_
    have hg0 : GdL w.d 0 ((Expr.proj SN i Sx).instantiateList V) := gdInst_link w.d _ _ (h5.good hR.inst) h4
    have hlb := lbr_of_gd0 hk₂.wf v1 hg0
    have hvv : ∃ S i x, σ₂.store.viewE? v.1 = some (.proj S i x) := by
      rw [inst_proj] at v1
      obtain ⟨S', x', hv', -⟩ := decodeE_proj_inv v1
      exact ⟨S', i, x', hv'⟩
    refine h.next hk₂ hx₂ k₂.wf h.sb h.a h.e ⟨hm, hlb, hvv, _, ⟨_, ⟨(Expr.proj SN i Sx).instantiateList V, [], As⟩, v1, (noSat_iff hk₂.wf v1).mpr hg0.2,
      LvR.refl _, hg0, .nil, (k₂.args (Nat.zero_le _) (Nat.zero_le _) h6).monoHi k₂.nx, rfl⟩, ?_⟩
    have := hP.keep k₂ (Nat.zero_le _)
    simp only [TState.term] at this
    simp only [TState.term, hg0.closed]
    exact this
  obtain ⟨he', Y, W, y1, y2, y3, y4⟩ := hval
  obtain ⟨f, hf⟩ : ∃ f, Red.appFn y σ = .ok (f, σ) ∧ σ.store.decodeE f = some Y.getAppFn := by
    obtain ⟨f, f1, f2⟩ := rd_appFnS y1
    exact ⟨f, Red.readS_ok.mpr ⟨f1, rfl⟩, f2⟩
  obtain ⟨vf, hvf⟩ := rd_view_some hf.2
  refine Goes.run hf.1 (Goes.run (view_run hvf) ?_)
  cases vf
  case const c us =>
    obtain ⟨N, US, hc, hu, hY⟩ := rd_shape hvf hf.2
    dsimp only
    obtain ⟨args, a1, a2⟩ := rd_appArgsAccS (acc := []) (As := []) y1 rfl
    rw [List.append_nil] at a2
    refine Goes.run (Red.readS_ok.mpr ⟨a1, rfl⟩) ?_
    obtain ⟨o, o1, o2⟩ := ctorField_run (i := i) (n := args.length) hF h.kok hS hc hu
    refine Goes.run o1 ?_
    cases o with
    | none => exact build
    | some j =>
      obtain ⟨E, hE⟩ := o2 j rfl
      dsimp only
      refine Goes.ite (fun _ => Goes.pure hh1) fun hc0 => ?_
      have hlen := rd_mapM_length a2
      have hj := hE.lt'
      cases hja : args[j]? with
      | none => rw [List.getElem?_eq_getElem hj] at hja; cases hja
      | some fh =>
        dsimp only
        refine Goes.pure ?_
        have hjY : j < Y.getAppArgs.length := by rw [hlen]; exact hj
        have hdf : σ.store.decodeE fh = some Y.getAppArgs[j] := by
          have := ProjH.mapM_getElem? a2 j
          rw [hja, List.getElem?_eq_getElem hjY] at this
          simpa using this
        have hYe : Y = Expr.mkAppN (.const N US) Y.getAppArgs := by rw [← hY, Expr.mkAppN_getApp]
        have hgf : GdL w.d W.length Y.getAppArgs[j] := by
          have hgs : GdS W.length (Expr.mkAppN (.const N US) Y.getAppArgs) := by rw [← hYe]; exact ⟨y2.1.bound, y2.2⟩
          have := (gdS_args hgs).2 _ (List.getElem_mem hjY)
          exact ⟨⟨this.1, Expr.WScoped.getAppArgs y2.1.scope _ (List.getElem_mem hjY)⟩, this.2⟩
        have hc' : cM s.mode = false := by unfold cM; exact decide_eq_false hm
        have hSx : Sx.instantiateList V = Expr.mkAppN (.const N US) (Y.getAppArgs.map (·.instantiateList W)) := by
          rw [y4]; exact (congrArg (Expr.instantiateList · W) hYe).trans inst_const_app
        have hmap : (Y.getAppArgs.map (·.instantiateList W)).length = args.length := by rw [List.length_map, hlen]
        have hred := hE.reduce hmap (by rw [List.length_map]; exact hjY)
        rw [List.getElem_map] at hred
        have hup : Up .verified w.eager q.env (cM s.mode) w.d (Expr.mkAppN (Y.getAppArgs[j].instantiateList W) As)
            (TState.term ⟨.proj SN i Sx, V, As⟩) := by
          rw [hc']
          simp only [TState.term, inst_proj]
          refine (Up.proj (s := Expr.mkAppN (.const N US) (Y.getAppArgs.map (·.instantiateList W))) ?_ hred).mkAppN _
          rw [hSx]
          exact Ends.whnf (hE.ends hF _)
        exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a he' ⟨_, ⟨Y.getAppArgs[j], ⟨Y.getAppArgs[j], W, As⟩, hdf, (noSat_iff h.kok.wf hdf).mpr hgf.2, LvR.refl _, hgf,
          y3, h6, rfl⟩,
          (hP.up hup).less (by unfold MS.paid; dsimp only; omega)⟩
  all_goals exact build

/-- **R11: an open projection.** -/
theorem projOpen_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {S x : Handle} {i : Nat} (h : Lk w q .disp s σ)
    (hv : σ.store.viewE? s.t = some (.proj S i x)) (hm : s.mode ≠ 1) : Goes w q σ (rProjOpen w s S i x) := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  obtain ⟨-, X, hH, hPr⟩ := h.disp
  obtain ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩ := id hH
  dsimp only at h3 h4 h5 h6 h7
  obtain ⟨SN, Sx, hS, hx, rfl⟩ := rd_shape hv h1
  obtain rfl := h3.zero
  subst h7
  have hgx := h4.proj
  have hval : ValAt q.env w.d σ.store s.A s.sb (placeLo s.mode) s.A.nx x s.e (Sx.instantiateList V) := ⟨h.e, Sx, V, hx, hgx, h5, rfl⟩
  intro l s' σ' hr
  unfold rProjOpen at hr
  obtain ⟨⟨A', y, e', b⟩, σ₁, g1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hk₁, k₁, enx, hval', hcl⟩ := followVar_runs hF x s.e _ _ _ _ _ _ g1 _ _ _ _ h.kok h.wf hval hval
  dsimp only at k₁ enx hval' hcl
  have hx₁ := k₁.ext
  have hH1 := hH.keep k₁ (Nat.zero_le _) (Nat.zero_le _)
  have hP1 := hPr.keep k₁ (Nat.zero_le _)
  have h1' := decodeE_ext hx₁ h1
  have hS1 := decodeN_ext hx₁ hS
  have h5' := (k₁.envs (Nat.zero_le _) h5).monoHi k₁.nx
  have h6' := (k₁.args (Nat.zero_le _) (Nat.zero_le _) h6).monoHi k₁.nx
  have hd1 : Lk w q .disp { s with A := A' } σ₁ := h.next hk₁ hx₁ k₁.wf h.sb h.a h.e ⟨_, hH1, hP1⟩
  rw [← enx] at hval'
  refine (show Goes w q σ₁ _ from ?_) l s' σ' hr
  clear hr
  cases b with
  | false => exact openRest_goes hF rfl rfl hd1 hm hS1 h1' (by dsimp only; rw [lbr_ext hx₁ h1]; exact h2) h4 h5' h6' hP1 hval'
  | true =>
    obtain ⟨hy, hgy⟩ := hcl rfl
    have hgK : GdL w.d 0 (.proj SN i (Sx.instantiateList V)) := by
      have := gdInst_link w.d _ _ (h5.good hR.inst) h4
      rwa [inst_proj] at this
    dsimp only
    refine Goes.bind (Q := fun st r => st.decodeE r = some (.proj SN i (Sx.instantiateList V))) (step_iff_run.mp (certs_mkProj hk₁ hS1 hy)) fun K σ₂ hk₂ hx₂ hK => ?_
    have k₂ := Kp.ofExt (env := q.env) (d := w.d) k₁.wf hx₂ 0 (placeLo s.mode)
    have hA2 := k₂.args (Nat.zero_le _) (Nat.zero_le _) h6'
    have hlb := lbr_of_gd0 hk₂.wf hK hgK
    have hsat := (noSat_iff hk₂.wf hK).mpr hgK.2
    obtain ⟨S', x', hvK, -⟩ := decodeE_proj_inv hK
    have hP2 : Prog q.env w.eager w.d w.rank q.cc q.X0 σ₂.store A' s.mode s.sb s.n s.paid (Expr.mkAppN (.proj SN i (Sx.instantiateList V)) As) := by
      have := hP1.keep k₂ (Nat.zero_le _)
      simp only [TState.term, inst_proj] at this
      exact this
    have hP2' : Prog q.env w.eager w.d w.rank q.cc q.X0 σ₂.store A' s.mode s.sb s.n s.paid (TState.term ⟨.proj SN i (Sx.instantiateList V), [], As⟩) := by
      simp only [TState.term, hgK.closed]; exact hP2
    have hHK : HeadAt q.env w.d σ₂.store s.sb 0 { s with A := A', t := K } (TState.term ⟨.proj SN i (Sx.instantiateList V), [], As⟩) :=
      ⟨_, ⟨.proj SN i (Sx.instantiateList V), [], As⟩, hK, hsat, LvR.refl _, hgK, .nil, hA2, rfl⟩
    refine Goes.run (probeU_run w.fe w.eager .whnfCore K σ₂) ?_
    cases hp : probeVal w.fe w.eager .whnfCore K σ₂ with
    | some v =>
      obtain ⟨V', e1, e2, e3⟩ := probe_sim hF.envwf hk₂ (kept_core _) hp hK hgK.1.scope
      have hpk : Lk w q .pk { s with A := A', t := K } σ₂ := hd1.next hk₂ hx₂ k₁.wf h.sb h.a h.e ⟨hm, hlb, ⟨S', i, x', hvK⟩, _, hHK, hP2'⟩
        (hf := fun _ => (hd1.first rfl).of_eq rfl rfl)
      exact pkAns_goes hpk hm hK hgK hvK hA2 hP2 e1 e2 e3
    | none =>
      have hd2 : Lk w q .disp { s with A := A', t := K } σ₂ := hd1.next hk₂ hx₂ k₁.wf h.sb h.a h.e ⟨_, hHK, hP2'⟩
        (hf := fun _ => (hd1.first rfl).of_eq rfl rfl)
      exact openRest_goes (V := []) hF rfl rfl hd2 hm (decodeN_ext hx₂ hS1) hK hsat hgK .nil hA2 hP2'
        (by rw [hgy.closed]; exact .node hval'.1 (decodeE_ext hx₂ hy) hgy)

end ConLecheX86.Link.Head
