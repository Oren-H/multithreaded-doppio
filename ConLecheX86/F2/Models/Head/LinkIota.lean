module

public import ConLecheX86.M2.KOK
public import ConLecheX86.F2.Models.Head.LinkFns
public import ConLecheX86.M3a.IotaRecLink
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.IotaRec

/-- No certificate is needed, read off the environment's table alone. -/
def noCertNearH (fe : EnvV) (isK : Bool) (induct : Handle) (n : Nat) : RM Bool := do
  if isK then pure true
  else if (fe.base.findH (← get).store induct).isSome then iotaNoCertH fe isK induct n
  else pure false

/-- **`wm_iota`'s model.** -/
def wmIotaH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM IotaAns := do
  if (Red.peelPisS (← get).store (mI + 1) cv.type).isSome = true then do
    match ← prepareMajorH fe eager k d c isK rules m with
    | .ctor major cj _ cvj cnP _ induct =>
      match rules.find? (fun r' => r'.ctor == cj) with
      | some rl => do
        let margs ← Red.appArgsArr major
        if margs.size = cnP + rl.nfields then do
          if ← noCertNearH fe isK induct (recFireLevelCountH rl cvj.lps) then do
            let body ← ruleBodyAtH fe (ruleBodyCompute fe) (c, cj, us)
            pure (.fire body major rl.nfields)
          else pure .ask
        else pure .no
      | none => pure .no
    | .stuck _ => pure .no
  else pure .no

/-- **What the iota step's answer says** of con-leche's rule, for every list of the arguments before the major `M`. -/
def IotaSays (eager : Bool) (env : Env) (d mI rP : Nat) (K : Name) (US : List Level) (M : Expr) (st : Store) : IotaAns → Prop
  | .no => ∀ ys : List Expr, ys.length = mI → (∀ y ∈ ys, y.WScoped d) →
      iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const K US) (ys ++ [M])) = .ok none
  | .ask => True
  | .fire body major nf => ∃ B H fs, st.decodeE body = some B ∧ B.WScoped d ∧ st.decodeE major = some (Expr.mkAppN H fs) ∧ nf ≤ fs.length ∧
      (∀ f ∈ fs, f.WScoped d) ∧ ∀ ys : List Expr, ys.length = mI → (∀ y ∈ ys, y.WScoped d) →
        iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const K US) (ys ++ [M])) =
          .ok (some (B.instantiateList ((ys ++ [M]).take (min rP (mI + 1)) ++ fs.drop (fs.length - nf)).reverse))

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {σ : RState}

theorem noCertNearH_runs (hs : KOKL P env fe σ) {T : Handle} {TN : Name} (hT : σ.store.decodeN T = some TN) (isK : Bool) (n : Nat) :
    Runs P env fe σ (noCertNearH fe isK T n) (fun _ b => b = true → iotaNoCert env.find? isK TN n = true) := by
  unfold noCertNearH
  refine runs_ite (fun hK => Runs.pure' hs fun _ => ?_) fun _ => ?_
  · subst hK; simp [iotaNoCert]
  · refine Runs.get_bind (runs_ite (fun _ => ?_) fun _ => Runs.pure' hs fun h => nomatch h)
    exact (iotaNoCertH_runs hs hT isK n).mono fun _ b _ h hb => by rw [← h]; exact hb

/-- **The iota step on the major alone.** -/
theorem iota_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {c us m : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {cN : Name}
    {usL : List Level} {M : Expr} {cvE : ConstantVal} {rulesE : List RecRule} (hs : KOKL P env fe σ) (hcv : σ.store.decCV cv = some cvE)
    (hrules : rules.mapM σ.store.decRule = some rulesE) (hfind : env.find? cN = some (.recInfo cvE mI rP isK rulesE)) (hc : σ.store.decodeN c = some cN)
    (hus : σ.store.decodeLs us = some usL) (hlvl : usL.length = cv.lps.length) (hmaj : σ.store.decodeE m = some M) (hwmaj : M.WScoped d) :
    Runs P env fe σ (wmIotaH fe eager k d c us cv mI isK rules m) (fun st o => IotaSays eager env d mI rP cN usL M st o) := by
  obtain ⟨-, -, hcvty⟩ := decCV_iff.mp hcv
  have hlvl' : usL.length = cvE.levelParams.length := by rw [decCV_lps_length hcv]; exact hlvl
  have hpeel := peelPisS_isSome' (mI + 1) hcvty
  have hrules_ok := Cached.EnvWF.rules_ok henv hfind
  have hrec : ∀ ys : List Expr, ys.length = mI → iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const cN usL) (ys ++ [M])) =
      if (Expr.peelPis (mI + 1) cvE.type).isSome = true then
        prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M >>=
          Cached.iotaRecK (mode := .verified) (pureFns .verified eager env) env d (ys ++ [M]) usL cvE mI rP isK rulesE
      else pure none := fun ys hy => by
    have hfn : (Expr.mkAppN (.const cN usL) (ys ++ [M])).getAppFn = .const cN usL := by rw [Expr.getAppFn_mkAppN]; rfl
    have hgA : (Expr.mkAppN (.const cN usL) (ys ++ [M])).getAppArgs = ys ++ [M] := by rw [Expr.getAppArgs_mkAppN]; rfl
    have h := Cached.iotaRec_rec (mode := .verified) (r := pureFns .verified eager env) (d := d) hfn hfind
    rw [hgA] at h
    rw [h]
    have hlen : (ys ++ [M]).length = mI + 1 := by simp [hy]
    have hget : (ys ++ [M]).getD mI (.bvar 0) = M := by simp [List.getD_eq_getElem?_getD, ← hy]
    rw [hget]
    by_cases hp : (Expr.peelPis (mI + 1) cvE.type).isSome = true
    · rw [ite_eq_left ⟨hlen, hlvl', hp⟩, ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp h.2.2), ite_eq_right hp]
  unfold wmIotaH
  refine Runs.get_bind ?_
  refine runs_ite (fun hp => ?_) fun hp => Runs.pure' hs fun ys hy _ => by rw [hrec ys hy, ite_eq_right (fun h => hp (hpeel.trans h))]; rfl
  rw [hpeel] at hp
  have hpm : Runs P env fe σ (prepareMajorH fe eager k d c isK rules m) (fun st v =>
      (∃ vE, st.decodeE v.expr = some vE ∧ Expr.WScoped d vE ∧
        prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M = .ok vE) ∧ MajorViewH.OK env st v) := by
    intro r s' h
    obtain ⟨a1, a2, a3⟩ := prepareMajorH_sim henv hk hs hc hrules hmaj hwmaj r s' h
    obtain ⟨-, -, b3⟩ := prepareMajorH_ok henv hk hs hc hrules hmaj hwmaj r s' h
    exact ⟨a1, a2, a3, b3⟩
  refine Runs.bind hpm fun v s₁ _ hs₁ hx₁ hv => ?_
  obtain ⟨⟨vE, hvE, hwv, hprep⟩, hok⟩ := hv
  have hrec : ∀ ys : List Expr, ys.length = mI → iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const cN usL) (ys ++ [M])) =
      Cached.iotaRecK (mode := .verified) (pureFns .verified eager env) env d (ys ++ [M]) usL cvE mI rP isK rulesE vE := fun ys hy => by
    rw [hrec ys hy, ite_eq_left hp, ex_bind_ok hprep]
  cases v with
  | stuck e =>
    obtain ⟨E, hE, hnc⟩ := hok
    obtain rfl := decodeE_det (show s₁.store.decodeE e = some vE from hvE) hE
    exact Runs.pure' hs₁ fun ys hy _ => by rw [hrec ys hy, Cached.iotaRecK_stuck hnc]; rfl
  | ctor major cj usj cvj cnP nF induct =>
    dsimp only
    obtain ⟨E, cjN, usjL, cvjE, inductN, hE, hcj, husj, hcvj, hind, hfnE, hfj⟩ := hok
    obtain rfl := decodeE_det hE (show s₁.store.decodeE major = some vE from hvE)
    have hrel := find_rule_rel hs₁.wf hcj (decRules_ext hx₁ hrules)
    cases hfr : rules.find? (fun r' => r'.ctor == cj) with
    | none =>
      rw [hfr] at hrel
      cases hfrE : rulesE.find? (fun r' => r'.ctor == cjN) with
      | some _ => rw [hfrE] at hrel; exact hrel.elim
      | none => exact Runs.pure' hs₁ fun ys hy _ => by rw [hrec ys hy, Cached.iotaRecK_norule hfnE hfj hfrE]; rfl
    | some rl =>
      rw [hfr] at hrel
      cases hfrE : rulesE.find? (fun r' => r'.ctor == cjN) with
      | none => rw [hfrE] at hrel; exact hrel.elim
      | some rlE =>
        rw [hfrE] at hrel
        dsimp only
        obtain ⟨hrhs, hfire, -⟩ := hrules_ok rlE (List.mem_of_find?_eq_some hfrE)
        obtain ⟨-, hnf, -, -⟩ := decRule_iff.mp hrel
        refine Runs.bind_read (fun a s₂ h => by obtain ⟨l, -, -, h3⟩ := Red.appArgsArr_ok.mp h; exact h3) fun margs hma => ?_
        obtain ⟨l, hl, rfl, -⟩ := Red.appArgsArr_ok.mp hma
        obtain ⟨hs', hleq, hdec⟩ := appArgsAccS_decode hE hl
        rw [List.append_nil] at hleq
        subst l
        have hszl : hs'.toArray.size = E.getAppArgs.length := by rw [List.size_toArray]; exact (mapM_length_some hdec).symm
        refine runs_ite (fun hsz => ?_) fun hsz => Runs.pure' hs₁ fun ys hy _ => by
          rw [hrec ys hy, Cached.iotaRecK_ctor hfnE hfj hfrE, ite_eq_right (by rw [← hszl, ← hnf]; exact hsz)]; rfl
        obtain ⟨-, hlpsj, -⟩ := decCV_iff.mp hcvj
        refine Runs.bind (noCertNearH_runs hs₁ hind isK _) fun nc s₂ _ hs₂ hx₂ hnc => ?_
        refine runs_ite (fun hnc' => ?_) fun _ => Runs.pure' hs₂ trivial
        have hx₀₂ := hx₁.trans hx₂
        refine Runs.bind (ruleBodyAtH_runs hs₂ (decodeN_ext hx₀₂ hc) (decodeN_ext hx₂ hcj) (decodeLs_ext hx₀₂ hus)) fun body s₃ _ hs₃ hx₃ hbody => ?_
        obtain ⟨cv', mI', rP', isK', rules', rl', h1, h2, hbd⟩ := hbody
        rw [hfind] at h1
        simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
        rw [hfrE] at h2
        obtain rfl := Option.some.inj h2
        have hsz' : E.getAppArgs.length = cnP + rlE.nfields := by rw [← hszl, ← hnf]; exact hsz
        refine Runs.pure' hs₃ ⟨_, E.getAppFn, E.getAppArgs, hbd, wscoped_instLevels (Expr.hasFvar_lamBody _ hrhs) _ _, by
          rw [Expr.mkAppN_getApp]; exact decodeE_ext (hx₂.trans hx₃) hE, by omega, Cached.allWS_getAppArgs hwv, fun ys hy _ => ?_⟩
        rw [hrec ys hy, Cached.iotaRecK_ctor hfnE hfj hfrE, ite_eq_left hsz', Cached.iotaCertGate_of]
        have hcert : Cached.iotaCertP (pureFns .verified eager env) env d cvE mI rP isK usL (ys ++ [M]) usjL cvjE inductN cnP rlE E.getAppArgs = .ok true := by
          have hcnt : recFireLevelCountH rl cvj.lps = (recFireComparands rlE cnP cvE.levelParams usL cvjE.levelParams (ys ++ [M]) rP).1.length := by
            rw [recFireComparands_fst_length]; exact recFireLevelCountH_eq hrel hlpsj
          have h := hnc hnc'
          rw [hcnt] at h
          unfold Cached.iotaCertP
          dsimp only
          rw [iotaCaseAt_noCert h]
          rfl
        rw [ex_bind_ok hcert, Cached.iotaRecFire_true]
        have hlen : (ys ++ [M]).length = mI + 1 := by simp [hy]
        have h1 : (ys ++ [M]).take rP = (ys ++ [M]).take (min rP (mI + 1)) := by rw [← hlen, List.take_eq_take_iff]; simp
        rw [h1, show E.getAppArgs.length - rl.nfields = cnP by rw [hsz', ← hnf]; omega]
        rfl

/-! ## The laws, together -/

/-- **The routines are the models above**, `lr` the walk that puts levels and values in at once. -/
structure RecForm (lr : Handle → Handle → Array Handle → RM Handle) (w : WmP) : Prop where
  force : w.C.force = fun A i => wmForceH lr A i
  inst : w.C.inst = fun A t e => wmInstH lr A t e
  lv : w.C.lv = fun t L => wmLvH w.fe t L
  iota : ∀ c us cv mI rP isK rules m, w.C.iota w.d c us (.recInfo cv mI rP isK rules) m = wmIotaH w.fe w.eager w.k w.d c us cv mI isK rules m
  iotaRec : ∀ c us cv mI rP isK rules args, w.C.iotaRec w.d c us (.recInfo cv mI rP isK rules) args =
    iotaRecH w.fe w.eager w.k w.d c us cv mI rP isK rules args.toArray

/-- Without temporary constants a constant found by its link is the one the view finds. -/
theorem link_empty {fe : EnvV} (h : fe.ovl = []) {st : Store} {n : Handle} {c : CInfoH} (hf : fe.base.findH st n = some c) : fe.findV st n = some c := by
  unfold EnvV.findV; rw [h]; exact hf

/-- The operations that a head normal form asks about are among the certified ones. -/
theorem natOpName_of_bin {N : Name} (h : N ∈ natBinNames ∨ N = byteArraySizeName) : natOpName N = true := by
  rcases h with h | rfl
  · simp only [natBinNames, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  · decide

/-- The table of a structure, by the environment of the table. -/
theorem _root_.ConLecheX86.Model.HeadEnv.tabSucc {P env : Env} {fe : EnvV} (h : ConLecheX86.Model.HeadEnv P) {σ : RState} (hk : KOKL P env fe σ) {SN : Name} {i : Nat} {E : ProjEntry}
    (hE : env.findProj? SN i = some E) : E.ctor ≠ natSuccName := by
  obtain ⟨T, h1, -, rfl⟩ := Env.findProj?_some hE
  have h2 := (Env.findTable?_mem h1).1
  rw [Kept.view_tables hk.base hk.view] at h2
  exact (h.tabs T h2).1

theorem _root_.ConLecheX86.Model.HeadEnv.tabLv {P env : Env} {fe : EnvV} (h : ConLecheX86.Model.HeadEnv P) {σ : RState} (hk : KOKL P env fe σ)
    (link : ∀ {n : Handle} {c : CInfoH}, fe.base.findH σ.store n = some c → fe.findV σ.store n = some c) {S : Handle} {T : ProjTableH} {cv : CValH} {caps : IndCapsH}
    (hT : fe.base.findTableH σ.store S = some T) (hS : fe.base.findH σ.store S = some (.indInfo cv caps)) : cv.lps.length = T.levelParams.length := by
  have hw : σ.store.declOf S ≠ 0 := fun h0 => by unfold EnvT.findH at hS; rw [h0] at hS; cases hS
  obtain ⟨SN, _, hN, -, -⟩ := hk.base.word S hw
  have hv := link hS
  have hTV : fe.findTableV σ.store S = some T := by
    unfold EnvT.findTableH at hT
    unfold EnvV.findTableV
    rw [hS] at hT; rw [hv]; exact hT
  have g1 := rd_findTableV hk.wf hk.view hN
  rw [hTV] at g1
  obtain ⟨pt, g2, g3⟩ := g1
  have g4 := rd_findV hk.view hN
  rw [hv] at g4
  obtain ⟨ci, g5, g6⟩ := g4
  obtain ⟨CV, Cp, g7, -, rfl⟩ := rd_decCI g5
  have g8 : CV.levelParams.length = pt.levelParams.length := by
    obtain ⟨m1, m2⟩ := Env.findTable?_mem g3
    rw [Kept.view_tables hk.base hk.view] at m1
    obtain ⟨-, cv', caps', p1, p2⟩ := h.tabs pt m1
    rw [m2.1, ← hk.base.find S SN hN, hS] at p1
    rw [show (some (CInfoH.indInfo cv caps)).bind σ.store.decCI = σ.store.decCI (.indInfo cv caps) from rfl, g5] at p1
    cases p1; exact p2
  have g9 := rd_mapM_length (rd_decCV g7).2.1
  simp only [Store.decPT, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at g2
  obtain ⟨_, -, ls, g10, _, -, _, -, rfl⟩ := g2
  have g11 := rd_mapM_length g10
  rw [← g9, g8]; exact g11

/-- **What the head machine's link asks for**, from the models: what is left are the walk `lr`, the tables that only
count (`seenBy`, `askRaw`, `enter`, `leave`), the names' numbers, the kept values' level names and `HeadEnv`. -/
theorem fnsLink_of {P env : Env} {w : WmP} {lr : Handle → Handle → Array Handle → RM Handle} (hC : RecForm lr w) (hlr : LrOK (LvE env) lr) (hG : LrG (LvE env) lr)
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
  force := fun hk hw hs => by rw [hC.force]; exact force_runs hlr hG hk hw hs
  inst := fun hk hw ht hs hE hg => by rw [hC.inst]; exact inst_runs hlr hG hk hw ht hs hE hg
  lv := fun hk ht hL h => by rw [hC.lv]; exact lv_runs hk ht hL h
  iota := fun hk hcv hrs hf hc hus hl hm hw => by
    rw [hC.iota]
    refine fun o σ' hr => ?_
    obtain ⟨g1, g2, g3⟩ := iota_runs envwf knot hk hcv hrs hf hc hus hl hm hw o σ' hr
    exact ⟨g1, g2, by cases o <;> exact g3⟩
  iotaRec := fun hk hcv hrs hf hc hus hl ha hn hw => by rw [hC.iotaRec]; exact iotaRec_runs envwf knot hk hcv hrs hf hc hus hl ha hn hw
  seenBy := seenBy
  askRaw := askRaw
  enter := enter
  leave := leave
  num := num
  opKind := fun h1 h2 => henv.ops _ _ h2 (natOpName_of_bin h1)
  opRec := fun h1 h2 => by have := hrec _ _ _ _ _ _ h2; rw [natOpName_of_bin (.inl h1)] at this; cases this
  tabLv := fun hk h1 h2 => henv.tabLv hk (link hk) h1 h2
  tabSucc := fun hk h => henv.tabSucc hk h
  numOp := numOp

end ConLecheX86.Link.Head
