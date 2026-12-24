-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M2.KOK
public import ConLecheX86.F2.Models.Head.LinkFns
public import ConLecheX86.F2.Models.Head.HotHeadLink
public import ConLecheX86.F2.Models.Head.Rk
public import ConLecheX86.M3k.CtxSwitch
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

/-- What is kept of a rule that has passed every test: nothing where the constructor's name has no link, or its arguments are too many for the entry. -/
def rkKeep (fe : EnvV) (r cj b : Handle) (nf na : Nat) : RM Unit := do
  if (fe.base.findH (← get).store cj).isSome ∧ na ≤ 65535 then rkPut (rkKey r cj) (.rule r cj b nf na) else pure ()

/-- **The rule for a major that is made ready**, and what is kept of it. -/
def ruleStepH (fe : EnvV) (c r : Handle) (isK : Bool) (rules : List RecRuleH) : MajorViewH → RM IotaAns
  | .ctor major cj _ cvj cnP _ induct =>
    match rules.find? (fun r' => r'.ctor == cj) with
    | some rl => do
      let margs ← Red.appArgsArr major
      if margs.size = cnP + rl.nfields then do
        if ← noCertNearH fe isK induct (recFireLevelCountH rl cvj.lps) then do
          let body ← ruleBodyAtH fe (ruleBodyCompute fe) (c, cj, nodeLs (← get).store r)
          rkKeep fe r cj body rl.nfields (cnP + rl.nfields)
          pure (.fire body major rl.nfields)
        else pure .ask
      else pure .no
    | none => pure .no
  | .stuck _ => pure .no

/-- **The short way**: the major's head normal form, a number made a constructor's application; a constructor by its link: the kept rule, or the rule; a name without a
link: con-leche's last question. -/
def shortH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM IotaAns := do
  let m₀ ← k.whnf d m
  let m₁ ← litToCtorIfNatH fe eager m₀
  let σ ← get
  match headK fe σ.store m₁ with
  | .ctor cj usj cvj nP nF ind =>
    match rkRule σ r cj (numA σ.store m₁) with
    | some (b, nf) => pure (.fire b m₁ nf)
    | none => ruleStepH fe c r isK rules (.ctor m₁ cj usj cvj nP nF ind)
  | .far => do ruleStepH fe c r isK rules (← majorToCtorH fe eager k d c isK rules m₁)
  | .other => pure .no

/-- The major made ready by con-leche's `prepareMajor`. -/
def slowH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM IotaAns := do
  ruleStepH fe c r isK rules (← prepareMajorH fe eager k d c isK rules m)

/-- **A major that is no constructor's application as it stands**: the short way where the recursor is known to allow it, or passes the tests. -/
def prepH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM IotaAns := do
  let σ ← get
  if rkShort σ r = true then shortH fe eager k d c r isK rules m
  else if (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true then
    if shortOK fe σ.store isK rules = true then do
      rkPut (rkKey r 0) (.short r)
      shortH fe eager k d c r isK rules m
    else slowH fe eager k d c r isK rules m
  else pure .no

/-- **`wm_iota`'s model**, at the recursor's node `r`. A major that is a constructor's application by its head's link, and not `Nat.succ` of one argument, is ready as it
stands: the kept rule is asked before anything else. -/
def wmIotaH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM IotaAns := do
  let σ ← get
  let peel := (Red.peelPisS σ.store (mI + 1) cv.type).isSome
  match headK fe σ.store m with
  | .ctor cj usj cvj nP nF ind =>
    if M3c.wkIs fe cj .natSuccName = true ∧ numA σ.store m = 1 then
      if σ.store.lsLen? usj = some 0 then prepH fe eager k d c r cv mI isK rules m
      else if peel = true then slowH fe eager k d c r isK rules m else pure .no
    else
      match rkRule σ r cj (numA σ.store m) with
      | some (b, nf) => pure (.fire b m nf)
      | none => if peel = true then ruleStepH fe c r isK rules (.ctor m cj usj cvj nP nF ind) else pure .no
  | .far => if peel = true then slowH fe eager k d c r isK rules m else pure .no
  | .other => prepH fe eager k d c r cv mI isK rules m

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
    Runs P env fe σ (noCertNearH fe isK T n) (fun _ b => b = true → iotaNoCert env.find? isK TN n = true ∧ (isK = false → (P.find? TN).isSome = true)) := by
  unfold noCertNearH
  refine runs_ite (fun hK => Runs.pure' hs fun _ => ?_) fun _ => ?_
  · subst hK; exact ⟨by simp [iotaNoCert], fun h => nomatch h⟩
  · refine Runs.get_bind (runs_ite (fun hl => ?_) fun _ => Runs.pure' hs fun h => nomatch h)
    refine (iotaNoCertH_runs hs hT isK n).mono fun _ b _ h hb => ⟨by rw [← h]; exact hb, fun _ => ?_⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hl
    have h1 := hs.base.find T TN hT
    rw [hc, Option.bind_some] at h1
    obtain ⟨-, ci, hci⟩ := EnvOK.findH_dec hs.base hc
    rw [← h1, hci]; rfl

/-! ## The recursor's facts -/

/-- **The recursor of the call**: its node, its record as the environment and its prefix have it. -/
structure RecFacts (P env : Env) (st : Store) (c r : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (cN : Name) (usL : List Level)
    (cvE : ConstantVal) (rulesE : List RecRule) : Prop where
  hcv : st.decCV cv = some cvE
  hrules : rules.mapM st.decRule = some rulesE
  hfind : env.find? cN = some (.recInfo cvE mI rP isK rulesE)
  hfindP : P.find? cN = some (.recInfo cvE mI rP isK rulesE)
  hc : st.decodeN c = some cN
  hr : st.decodeE r = some (.const cN usL)
  hlvl : usL.length = cvE.levelParams.length

variable {c r m : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {cN : Name} {usL : List Level} {M : Expr} {cvE : ConstantVal}
  {rulesE : List RecRule}

theorem RecFacts.ext {st st' : Store} (hx : st.Ext st') (F : RecFacts P env st c r cv mI rP isK rules cN usL cvE rulesE) :
    RecFacts P env st' c r cv mI rP isK rules cN usL cvE rulesE :=
  ⟨ConLecheX86.Link.decCV_ext hx F.hcv, decRules_ext hx F.hrules, F.hfind, F.hfindP, decodeN_ext hx F.hc, decodeE_ext hx F.hr, F.hlvl⟩

/-- The levels of the recursor's node. -/
theorem RecFacts.levels {st : Store} (F : RecFacts P env st c r cv mI rP isK rules cN usL cvE rulesE) : st.decodeLs (nodeLs st r) = some usL := by
  obtain ⟨nh, ush, hv, -, -, -, hu⟩ := decodeE_const_inv F.hr
  unfold nodeLs; rw [hv]; exact hu

/-- con-leche's rule, for every list of the other arguments, where the type has no binders. -/
theorem iota_nopeel (hfind : env.find? cN = some (.recInfo cvE mI rP isK rulesE)) (hp : ¬ (Expr.peelPis (mI + 1) cvE.type).isSome = true) (ys : List Expr)
    (hy : ys.length = mI) : iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const cN usL) (ys ++ [M])) = .ok none := by
  have hfn : (Expr.mkAppN (.const cN usL) (ys ++ [M])).getAppFn = .const cN usL := by rw [Expr.getAppFn_mkAppN]; rfl
  have hgA : (Expr.mkAppN (.const cN usL) (ys ++ [M])).getAppArgs = ys ++ [M] := by rw [Expr.getAppArgs_mkAppN]; rfl
  have h := Cached.iotaRec_rec (mode := .verified) (r := pureFns .verified eager env) (d := d) hfn hfind
  rw [hgA] at h
  rw [h, ite_eq_right (fun h => hp h.2.2)]; rfl

/-- con-leche's rule, for every list of the other arguments, behind the major made ready. -/
theorem iota_ready (hfind : env.find? cN = some (.recInfo cvE mI rP isK rulesE)) (hlvl : usL.length = cvE.levelParams.length)
    (hp : (Expr.peelPis (mI + 1) cvE.type).isSome = true) {vE : Expr}
    (hprep : prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M = .ok vE) (ys : List Expr) (hy : ys.length = mI) :
    iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const cN usL) (ys ++ [M])) =
      Cached.iotaRecK (mode := .verified) (pureFns .verified eager env) env d (ys ++ [M]) usL cvE mI rP isK rulesE vE := by
  have hfn : (Expr.mkAppN (.const cN usL) (ys ++ [M])).getAppFn = .const cN usL := by rw [Expr.getAppFn_mkAppN]; rfl
  have hgA : (Expr.mkAppN (.const cN usL) (ys ++ [M])).getAppArgs = ys ++ [M] := by rw [Expr.getAppArgs_mkAppN]; rfl
  have h := Cached.iotaRec_rec (mode := .verified) (r := pureFns .verified eager env) (d := d) hfn hfind
  rw [hgA] at h
  have hlen : (ys ++ [M]).length = mI + 1 := by simp [hy]
  have hget : (ys ++ [M]).getD mI (.bvar 0) = M := by simp [List.getD_eq_getElem?_getD, ← hy]
  rw [h, hget, ite_eq_left ⟨hlen, hlvl, hp⟩, ex_bind_ok hprep]

/-- **The fired rule**: where no certificate is needed, con-leche's answer is the body with the arguments put in. -/
theorem iota_fired (hfind : env.find? cN = some (.recInfo cvE mI rP isK rulesE)) (hlvl : usL.length = cvE.levelParams.length)
    (hp : (Expr.peelPis (mI + 1) cvE.type).isSome = true) {vE : Expr}
    (hprep : prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M = .ok vE) (hwv : Expr.WScoped d vE) {cjN inductN : Name} {usjL : List Level}
    {cvjE : ConstantVal} {cnP nF : Nat} {rlE : RecRule} (hfn : vE.getAppFn = .const cjN usjL) (hfj : env.find? cjN = some (.ctorInfo cvjE cnP nF inductN))
    (hfr : rulesE.find? (fun r' => r'.ctor == cjN) = some rlE) (hsz : vE.getAppArgs.length = cnP + rlE.nfields)
    (hnc : iotaNoCert env.find? isK inductN (recFireLevelCount rlE cvjE.levelParams) = true) (hrhs : rlE.rhs.hasFvar = false) {st : Store} {b major : Handle}
    (hb : st.decodeE b = some ((rlE.rhs.lamBody (rP + rlE.nfields)).instantiateLevelParams cvE.levelParams usL)) (hm : st.decodeE major = some vE) :
    IotaSays eager env d mI rP cN usL M st (.fire b major rlE.nfields) := by
  refine ⟨_, vE.getAppFn, vE.getAppArgs, hb, wscoped_instLevels (Expr.hasFvar_lamBody _ hrhs) _ _, by rw [Expr.mkAppN_getApp]; exact hm, by lia,
    Cached.allWS_getAppArgs hwv, fun ys hy _ => ?_⟩
  rw [iota_ready hfind hlvl hp hprep ys hy, Cached.iotaRecK_ctor hfn hfj hfr, ite_eq_left hsz, Cached.iotaCertGate_of]
  have hcert : Cached.iotaCertP (pureFns .verified eager env) env d cvE mI rP isK usL (ys ++ [M]) usjL cvjE inductN cnP rlE vE.getAppArgs = .ok true := by
    have h := hnc
    rw [← recFireComparands_fst_length rlE cnP cvE.levelParams usL cvjE.levelParams (ys ++ [M]) rP] at h
    unfold Cached.iotaCertP
    dsimp only
    rw [iotaCaseAt_noCert h]
    rfl
  rw [ex_bind_ok hcert, Cached.iotaRecFire_true]
  have hlen : (ys ++ [M]).length = mI + 1 := by simp [hy]
  have h1 : (ys ++ [M]).take rP = (ys ++ [M]).take (min rP (mI + 1)) := by rw [← hlen, List.take_eq_take_iff]; simp
  rw [h1, show vE.getAppArgs.length - rlE.nfields = cnP by rw [hsz]; lia]
  rfl

/-! ## What is kept -/

theorem rkPut_runs (hs : KOKL P env fe σ) {e : RkSlot} (h : RkSlotOK P σ.store e) (x : Nat) : Runs P env fe σ (rkPut x e) (fun _ _ => True) := by
  intro o σ' hr
  cases hr
  exact ⟨hs.rkPut _ h, Store.Ext.refl _, trivial⟩

theorem rkKeep_runs (hs : KOKL P env fe σ) {cj b : Handle} {nf na : Nat} (h : (fe.base.findH σ.store cj).isSome = true → RkSlotOK P σ.store (.rule r cj b nf na)) :
    Runs P env fe σ (rkKeep fe r cj b nf na) (fun _ _ => True) := by
  unfold rkKeep
  exact Runs.get_bind (runs_ite (fun hw => rkPut_runs hs (h hw.1) _) fun _ => Runs.pure' hs trivial)

/-! ## The rule for a major made ready -/

theorem ruleStep_runs (henv : EnvWF env) (hs : KOKL P env fe σ) (F : RecFacts P env σ.store c r cv mI rP isK rules cN usL cvE rulesE)
    (hp : (Expr.peelPis (mI + 1) cvE.type).isSome = true) {v : MajorViewH} {vE : Expr} (hv : σ.store.decodeE v.expr = some vE) (hwv : Expr.WScoped d vE)
    (hok : MajorViewH.OK env σ.store v) (hprep : prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M = .ok vE) :
    Runs P env fe σ (ruleStepH fe c r isK rules v) (fun st o => IotaSays eager env d mI rP cN usL M st o) := by
  have hrules_ok := Cached.EnvWF.rules_ok henv F.hfind
  have hrec := iota_ready F.hfind F.hlvl hp hprep
  cases v with
  | stuck e =>
    obtain ⟨E, hE, hnc⟩ := hok
    obtain rfl := decodeE_det (show σ.store.decodeE e = some vE from hv) hE
    exact Runs.pure' hs fun ys hy _ => by rw [hrec ys hy, Cached.iotaRecK_stuck hnc]; rfl
  | ctor major cj usj cvj cnP nF induct =>
    dsimp only [ruleStepH]
    obtain ⟨E, cjN, usjL, cvjE, inductN, hE, hcj, husj, hcvj, hind, hfnE, hfj⟩ := hok
    obtain rfl := decodeE_det hE (show σ.store.decodeE major = some vE from hv)
    have hrel := find_rule_rel hs.wf hcj F.hrules
    cases hfr : rules.find? (fun r' => r'.ctor == cj) with
    | none =>
      rw [hfr] at hrel
      cases hfrE : rulesE.find? (fun r' => r'.ctor == cjN) with
      | some _ => rw [hfrE] at hrel; exact hrel.elim
      | none => exact Runs.pure' hs fun ys hy _ => by rw [hrec ys hy, Cached.iotaRecK_norule hfnE hfj hfrE]; rfl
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
        refine runs_ite (fun hsz => ?_) fun hsz => Runs.pure' hs fun ys hy _ => by
          rw [hrec ys hy, Cached.iotaRecK_ctor hfnE hfj hfrE, ite_eq_right (by rw [← hszl, ← hnf]; exact hsz)]; rfl
        obtain ⟨-, hlpsj, -⟩ := decCV_iff.mp hcvj
        refine Runs.bind (noCertNearH_runs hs hind isK _) fun nc s₂ _ hs₂ hx₂ hnc => ?_
        refine runs_ite (fun hnc' => ?_) fun _ => Runs.pure' hs₂ trivial
        have F₂ := F.ext hx₂
        refine Runs.get_bind ?_
        refine Runs.bind (ruleBodyAtH_runs hs₂ F₂.hc (decodeN_ext hx₂ hcj) F₂.levels) fun body s₃ _ hs₃ hx₃ hbody => ?_
        obtain ⟨cv', mI', rP', isK', rules', rl', h1, h2, hbd⟩ := hbody
        rw [F.hfind] at h1
        simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
        rw [hfrE] at h2
        obtain rfl := Option.some.inj h2
        have hsz' : E.getAppArgs.length = cnP + rlE.nfields := by rw [← hszl, ← hnf]; exact hsz
        obtain ⟨hnc1, hncP⟩ := hnc hnc'
        rw [recFireLevelCountH_eq hrel hlpsj] at hnc1
        have hsays : ∀ st, s₃.store.Ext st → IotaSays eager env d mI rP cN usL M st (.fire body major rl.nfields) := fun st hx => by
          rw [show rl.nfields = rlE.nfields from hnf]
          exact iota_fired F.hfind F.hlvl hp hprep hwv hfnE hfj hfrE hsz' hnc1 hrhs (decodeE_ext hx hbd) (decodeE_ext ((hx₂.trans hx₃).trans hx) hE)
        refine Runs.bind (rkKeep_runs hs₃ fun hl => ?_) fun _ s₄ _ hs₄ hx₄ _ => Runs.pure' hs₄ (hsays _ hx₄)
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hl
        have hcj₃ := decodeN_ext (hx₂.trans hx₃) hcj
        have hfjP : P.find? cjN = some (.ctorInfo cvjE cnP nF inductN) := by
          have g1 := hs₃.base.find cj cjN hcj₃
          rw [hci, Option.bind_some] at g1
          obtain ⟨-, ci', hci'⟩ := EnvOK.findH_dec hs₃.base hci
          rw [hci'] at g1
          have g2 := hs₃.ext.find _ _ g1.symm
          rw [hfj] at g2
          rw [← g1, ← g2]
        refine ⟨s₃.store.ctx, cN, usL, cjN, cvE, mI, rP, isK, rulesE, rlE, cvjE, cnP, nF, inductN, decodeE_ext (hx₂.trans hx₃) F.hr, hcj₃, F.hfindP, F.hlvl, hp, hfrE, hfjP,
          hnf, by rw [show rl.nfields = rlE.nfields from hnf], ?_, hbd⟩
        cases hK : isK with
        | true => rfl
        | false =>
          rw [hK] at hnc1
          obtain ⟨ciT, hT⟩ := Option.isSome_iff_exists.mp (hncP hK)
          unfold iotaNoCert ctorFamily at hnc1 ⊢
          rw [hs₃.ext.find _ _ hT] at hnc1
          rw [hT]; exact hnc1

/-! ## A hit -/

/-- **A kept rule is con-leche's answer** for a major that is made ready with the rule's constructor over the kept number of arguments at its head. -/
theorem hit_says (henv : EnvWF env) (hs : KOKL P env fe σ) (F : RecFacts P env σ.store c r cv mI rP isK rules cN usL cvE rulesE) {major cj usj : Handle} {cvj : CValH}
    {nP nF nf : Nat} {ind b : Handle} {vE : Expr} (hv : σ.store.decodeE major = some vE) (hwv : Expr.WScoped d vE)
    (hok : MajorViewH.OK env σ.store (.ctor major cj usj cvj nP nF ind)) (hprep : prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M = .ok vE)
    (hhit : rkRule σ r cj vE.getAppArgs.length = some (b, nf)) : IotaSays eager env d mI rP cN usL M σ.store (.fire b major nf) := by
  obtain ⟨G, K, us, cn, cv', mI', rP', isK', rules', rl, cvj', nP', nF', T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs.rkOK _ _ (rkRule_some hhit)
  obtain ⟨E, cjN, usjL, cvjE, inductN, hE, hcj, -, -, -, hfnE, hfj⟩ := hok
  obtain rfl := decodeE_det hE hv
  have e1 : (σ.store.withCtx G).decodeE r = some (.const cN usL) := decode_closed' hs.wf F.hr rfl
  rw [e1] at h1
  simp only [Option.some.injEq, Expr.const.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rw [F.hfindP] at h3
  simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at h3
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
  rw [decodeN_withCtx, hcj] at h2
  obtain rfl := Option.some.inj h2
  have h7' := hs.ext.find _ _ h7
  rw [hfj] at h7'
  simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h7'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h7'
  have hrhs : rl.rhs.hasFvar = false := (Cached.EnvWF.rules_ok henv F.hfind rl (List.mem_of_find?_eq_some h6)).1
  subst h8
  refine iota_fired F.hfind F.hlvl h5 hprep hwv hfnE hfj h6 h9 (iotaNoCert_kept hs.ext h10) hrhs ?_ hv
  exact decode_closed (G := G) hs.wf h11 (by rw [Expr.hasFvar_instantiateLevelParams]; exact Expr.hasFvar_lamBody _ hrhs) σ.store.ctx

/-! ## What stands at the head -/

section Head

variable {st : Store}

/-- A term's spine has a head and a number of arguments. -/
theorem spine_some (hwf : st.WF) : ∀ {m : Handle} {M : Expr}, st.decodeE m = some M → ∀ k, ∃ g n, Red.appFnS st m = some g ∧ Red.numArgsS st m k = some n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro M hm k
    obtain ⟨v, hv⟩ := viewE_isSome_of_decodeE hm
    rw [Red.appFnS, Red.numArgsS, hv]
    by_cases happ : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := happ
      have h1 := decodeE_of_view hwf hv
      dsimp only at h1
      rw [hm] at h1
      cases h2 : st.decodeE f with
      | none => rw [h2] at h1; simp [opt2] at h1
      | some F =>
        cases h3 : st.decodeE a with
        | none => rw [h2, h3] at h1; simp [opt2] at h1
        | some A =>
          rw [h2, h3] at h1
          obtain rfl : M = .app F A := by simpa [opt2] using h1
          obtain ⟨f', a', hv', hlt, -, -, -⟩ := decodeE_app_inv hm
          rw [hv] at hv'
          cases hv'
          simp only [hlt, ↓reduceIte]
          exact ih f hlt h2 (k + 1)
    · cases v <;> first | exact ⟨_, _, rfl, rfl⟩ | exact absurd ⟨_, _, rfl⟩ happ

theorem headK_ctor {cj usj : Handle} {cvj : CValH} {nP nF : Nat} {ind : Handle} (h : headK fe st m = .ctor cj usj cvj nP nF ind) :
    ∃ g, Red.appFnS st m = some g ∧ st.viewE? g = some (.const cj usj) ∧ fe.base.findH st cj = some (.ctorInfo cvj nP nF ind) := by
  unfold headK at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · rename_i cj' usj' hv
      split at h
      · rename_i cvj' nP' nF' ind' hf
        cases h
        exact ⟨g, hg, hv, hf⟩
      · cases h
      · cases h
    · cases h

/-- A constructor's application by its head's link: the view that con-leche's `prepareMajor` gives. -/
theorem headK_ok (hs : KOKL P env fe σ) (hlink : ∀ {n : Handle} {x : CInfoH}, fe.base.findH σ.store n = some x → fe.findV σ.store n = some x)
    (hm : σ.store.decodeE m = some M) {cj usj : Handle} {cvj : CValH} {nP nF : Nat} {ind : Handle} (h : headK fe σ.store m = .ctor cj usj cvj nP nF ind) :
    MajorViewH.OK env σ.store (.ctor m cj usj cvj nP nF ind) := by
  obtain ⟨g, hg, hv, hf⟩ := headK_ctor h
  have h1 := ConLecheX86.Link.appFnS_decode hm hg
  obtain ⟨cjN, usjL, h2, h3, h4⟩ : ∃ cjN usjL, M.getAppFn = .const cjN usjL ∧ σ.store.decodeN cj = some cjN ∧ σ.store.decodeLs usj = some usjL := by
    have h5 := decodeE_of_view hs.wf hv
    dsimp only at h5
    rw [h1] at h5
    cases h6 : σ.store.decodeN cj with
    | none => rw [h6] at h5; simp [opt2] at h5
    | some N =>
      cases h7 : σ.store.decodeLs usj with
      | none => rw [h6, h7] at h5; simp [opt2] at h5
      | some L => rw [h6, h7] at h5; exact ⟨N, L, by simpa [opt2] using h5, rfl, rfl⟩
  obtain ⟨ci, hci, hfe⟩ := findV_find hs.toKOK h3 (hlink hf)
  obtain ⟨cvjE, TN, hcvj, hT, rfl⟩ := IP.decCI_ctorInfo hci
  exact ⟨M, cjN, usjL, cvjE, TN, hm, h3, h4, hcvj, hT, h2, hfe⟩

/-- Anything else at the head is no constructor's application for con-leche. -/
theorem headK_other (hs : KOKL P env fe σ) (hlink : ∀ {n : Handle} {x : CInfoH}, fe.base.findH σ.store n = some x → fe.findV σ.store n = some x)
    (hm : σ.store.decodeE m = some M) (h : headK fe σ.store m = .other) : isCtorApp env M = false := by
  obtain ⟨g, -, hg, -⟩ := spine_some hs.wf hm 0
  have h1 := ConLecheX86.Link.appFnS_decode hm hg
  unfold headK at h
  rw [hg] at h
  dsimp only at h
  unfold isCtorApp
  cases hM : M.getAppFn with
  | const N us =>
    rw [hM] at h1
    obtain ⟨nh, ush, hv, -, -, hn, -⟩ := decodeE_const_inv h1
    rw [hv] at h
    dsimp only at h ⊢
    cases hf : fe.base.findH σ.store nh with
    | none => rw [hf] at h; cases h
    | some x =>
      obtain ⟨ci, hci, hfe⟩ := findV_find hs.toKOK hn (hlink hf)
      rw [hfe]
      rw [hf] at h
      have h2 := decCI_some hci
      cases x <;> cases ci <;> simp only at h h2 ⊢ <;> cases h
  | _ => rfl

/-- The number of the arguments. -/
theorem numA_eq (hwf : st.WF) (hm : st.decodeE m = some M) : numA st m = M.getAppArgs.length := by
  obtain ⟨-, n, -, hn⟩ := spine_some hwf hm 0
  unfold numA; rw [hn]
  simpa using ConLecheX86.Link.numArgsS_decode hm hn

end Head

/-! ## The major made ready, on con-leche's side -/

/-- A constructor's application that is no `Nat.succ x` is ready as it stands. -/
theorem prep_stands (hc : isCtorApp env M = true) (hs : isK = false → M.isNatSuccApp = false) :
    prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M = .ok M := by
  cases isK with
  | true => rw [IP.prepareMajor_K, Cached.mtc_isCtor hc]; rfl
  | false =>
    rw [IP.prepareMajor_nonK, Cached.mtc_isCtor hc]
    show IP.pmJP .verified (pureFns .verified eager env) env d cN false rulesE M = _
    unfold IP.pmJP
    rw [hc, hs rfl]; rfl

/-- `majorToCtor` with no rule or two answers what it is given. -/
theorem mtc_two {X : Expr} (h2 : ∀ rl, rulesE ≠ [rl]) : majorToCtor .verified (pureFns .verified eager env) env d cN isK rulesE X = .ok X := by
  cases hc : isCtorApp env X with
  | true => rw [Cached.mtc_isCtor hc]; rfl
  | false => rw [Cached.mtc_notSingle hc h2]; rfl

/-- **The short way is con-leche's**: the head normal form of the major, a number made a constructor's application. -/
theorem prep_short (h2 : ∀ rl, rulesE ≠ [rl]) (hz : rulesNeverZero env.find? rulesE = true) (hM : isCtorApp env M = true → M.isNatSuccApp = true) {W : Expr}
    (hw : whnf .verified eager env d M = .ok W) :
    prepareMajor .verified (pureFns .verified eager env) env d cN false rulesE M = .ok (litToCtorIfNat env W) := by
  rw [IP.prepareMajor_nonK, mtc_two h2, IP.exc_bind_ok (a := M) rfl]
  unfold IP.pmJP
  have h3 : (isCtorApp env M && !M.isNatSuccApp) = false := by
    cases hc : isCtorApp env M with
    | false => rfl
    | true => rw [hM hc]; rfl
  have h4 : majorIsProof (pureFns .verified eager env) env d rulesE M = .ok false := by
    unfold majorIsProof; rw [ite_eq_left hz]; rfl
  rw [ite_eq_right (by rw [h3]; exact Bool.false_ne_true), IP.exc_bind_ok h4]
  rw [ite_eq_right Bool.false_ne_true, IP.exc_bind_ok (show (pureFns .verified eager env).whnf d M = .ok W from hw), mtc_two h2]

/-! ## The ways of a call -/

/-- The facts of a view for the rule. -/
theorem mv_ok {st : Store} {v : MajorViewH} {vE : Expr} (h : MVSim env d st v vE) : MajorViewH.OK env st v := by
  obtain ⟨hd, -, hcl⟩ := h
  cases v with
  | ctor e cj usj cvj nP nF induct =>
    obtain ⟨cjN, usjL, cvjE, inductN, ha, hb, hc, hd', he, hf⟩ := hcl
    exact ⟨vE, cjN, usjL, cvjE, inductN, hd, ha, hb, hd', he, hc, hf⟩
  | stuck e => exact ⟨vE, hd, hcl⟩

theorem slow_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) (hs : KOKL P env fe σ) (F : RecFacts P env σ.store c r cv mI rP isK rules cN usL cvE rulesE)
    (hp : (Expr.peelPis (mI + 1) cvE.type).isSome = true) (hm : σ.store.decodeE m = some M) (hw : M.WScoped d) :
    Runs P env fe σ (slowH fe eager k d c r isK rules m) (fun st o => IotaSays eager env d mI rP cN usL M st o) := by
  have hpm : Runs P env fe σ (prepareMajorH fe eager k d c isK rules m) (fun st v => ∃ vE, MVSim env d st v vE ∧
      prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE M = .ok vE) := fun o s' h => prepareMajorH_simV (recN := cN) henv hk hs F.hrules hm hw o s' h
  unfold slowH
  refine Runs.bind hpm fun v s₁ _ hs₁ hx₁ hv => ?_
  obtain ⟨vE, hmv, hprep⟩ := hv
  exact ruleStep_runs henv hs₁ (F.ext hx₁) hp hmv.1 hmv.2.1 (mv_ok hmv) hprep

theorem short_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hlink : ∀ {σ : RState} {n : Handle} {x : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some x → fe.findV σ.store n = some x)
    (hs : KOKL P env fe σ) (F : RecFacts P env σ.store c r cv mI rP isK rules cN usL cvE rulesE) (hp : (Expr.peelPis (mI + 1) cvE.type).isSome = true)
    (hK : isK = false) (h2 : ∀ rl, rulesE ≠ [rl]) (hz : rulesNeverZero env.find? rulesE = true) (hm : σ.store.decodeE m = some M) (hw : M.WScoped d)
    (hM : isCtorApp env M = true → M.isNatSuccApp = true) :
    Runs P env fe σ (shortH fe eager k d c r isK rules m) (fun st o => IotaSays eager env d mI rP cN usL M st o) := by
  subst hK
  have hwh : Runs P env fe σ (k.whnf d m) (SimE (whnf .verified eager env) d M) := fun o s' h => IP.whnf_runs hk hs hm hw o s' h
  unfold shortH
  refine Runs.bind hwh fun m₀ s₁ _ hs₁ hx₁ h0 => ?_
  obtain ⟨W, hd0, hw0, hW⟩ := h0
  have hlit : Runs P env fe s₁ (litToCtorIfNatH fe eager m₀) (fun st h => st.decodeE h = some (litToCtorIfNat env W)) := fun o s' h => IP.litToCtorIfNatH_runs henv hs₁ hd0 o s' h
  refine Runs.bind hlit fun m₁ s₂ _ hs₂ hx₂ hd1 => ?_
  have hw1 : Expr.WScoped d (litToCtorIfNat env W) := IP.wscoped_litToCtorIfNat hw0
  have hprep := prep_short (cN := cN) h2 hz hM hW
  have F₂ := F.ext (hx₁.trans hx₂)
  refine Runs.get_bind ?_
  cases hh : headK fe s₂.store m₁ with
  | ctor cj usj cvj nP nF ind =>
    have hok := headK_ok hs₂ (hlink hs₂) hd1 hh
    dsimp only
    cases hq : rkRule s₂ r cj (numA s₂.store m₁) with
    | some q =>
      rw [numA_eq hs₂.wf hd1] at hq
      exact Runs.pure' hs₂ (hit_says henv hs₂ F₂ hd1 hw1 hok hprep hq)
    | none => exact ruleStep_runs henv hs₂ F₂ hp hd1 hw1 hok hprep
  | far =>
    have hmt : Runs P env fe s₂ (majorToCtorH fe eager k d c false rules m₁) (fun st v => ∃ vE, MVSim env d st v vE ∧
        majorToCtor .verified (pureFns .verified eager env) env d cN false rulesE (litToCtorIfNat env W) = .ok vE) :=
      fun o s' h => majorToCtorH_simV (recN := cN) henv hk hs₂ F₂.hrules hd1 hw1 o s' h
    refine Runs.bind hmt fun v s₃ _ hs₃ hx₃ hv => ?_
    obtain ⟨vE, hmv, hv2⟩ := hv
    rw [mtc_two h2] at hv2
    cases hv2
    exact ruleStep_runs henv hs₃ (F₂.ext hx₃) hp hmv.1 hmv.2.1 (mv_ok hmv) hprep
  | other =>
    have hc := headK_other hs₂ (hlink hs₂) hd1 hh
    exact Runs.pure' hs₂ fun ys hy _ => by rw [iota_ready F.hfind F.hlvl hp hprep ys hy, Cached.iotaRecK_stuck hc]; rfl

/-- The tests before the short way, on con-leche's side. -/
theorem shortOK_pure (hs : KOKL P env fe σ) (hr : rules.mapM σ.store.decRule = some rulesE) (h : shortOK fe σ.store isK rules = true) :
    isK = false ∧ 2 ≤ rulesE.length ∧ rulesNeverZero P.find? rulesE = true := by
  unfold shortOK at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, by rw [M3c.rd_mapM_length hr]; exact h2, ?_⟩
  cases rules with
  | nil => cases h3
  | cons rl rest =>
    obtain ⟨rlE, restE, hrl, -, rfl⟩ := mapM_cons_some.mp hr
    dsimp only at h3
    have hfind : ∀ {n : Handle} {N : Name} {x : CInfoH}, σ.store.decodeN n = some N → fe.base.findH σ.store n = some x → ∃ ci, σ.store.decCI x = some ci ∧ P.find? N = some ci := by
      intro n N x hn hx
      have g1 := hs.base.find n N hn
      obtain ⟨-, ci, hci⟩ := EnvOK.findH_dec hs.base hx
      rw [hx, Option.bind_some, hci] at g1
      exact ⟨ci, hci, g1.symm⟩
    split at h3
    · rename_i cvj nP nF T hf
      obtain ⟨ci, hci, hP⟩ := hfind (decRule_iff.mp hrl).1 hf
      obtain ⟨cvjE, TN, -, hT, rfl⟩ := IP.decCI_ctorInfo hci
      split at h3
      · rename_i cvT caps hg
        obtain ⟨ci2, hci2, hP2⟩ := hfind hT hg
        obtain ⟨cvTE, capsE, -, hcaps, rfl⟩ := IP.decCI_indInfo hci2
        unfold rulesNeverZero ctorFamily
        dsimp only
        rw [hP]
        dsimp only
        rw [hP2]
        dsimp only
        rw [← (decCaps_some hcaps).2.2.2]; exact h3
      · cases h3
    · cases h3

theorem prep_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hlink : ∀ {σ : RState} {n : Handle} {x : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some x → fe.findV σ.store n = some x)
    (hs : KOKL P env fe σ) (F : RecFacts P env σ.store c r cv mI rP isK rules cN usL cvE rulesE) (hm : σ.store.decodeE m = some M) (hw : M.WScoped d)
    (hM : isCtorApp env M = true → M.isNatSuccApp = true) :
    Runs P env fe σ (prepH fe eager k d c r cv mI isK rules m) (fun st o => IotaSays eager env d mI rP cN usL M st o) := by
  have two : 2 ≤ rulesE.length → ∀ rl, rulesE ≠ [rl] := by rintro h rl rfl; simp at h
  unfold prepH
  refine Runs.get_bind (runs_ite (fun hq => ?_) fun _ => runs_ite (fun hp => ?_) fun hp => ?_)
  · obtain ⟨G, K, us, cv', mI', rP', rules', h1, h3, -, h5, h6, h7⟩ := hs.rkOK _ _ (rkShort_true hq)
    have e1 : (σ.store.withCtx G).decodeE r = some (.const cN usL) := decode_closed' hs.wf F.hr rfl
    rw [e1] at h1
    simp only [Option.some.injEq, Expr.const.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [F.hfindP] at h3
    simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at h3
    obtain ⟨rfl, rfl, rfl, hK, rfl⟩ := h3
    exact short_runs henv hk hlink hs F h5 hK (two h6) (rulesNeverZero_kept hs.ext h7) hm hw hM
  · rw [peelPisS_isSome' (mI + 1) (decCV_iff.mp F.hcv).2.2] at hp
    refine runs_ite (fun ho => ?_) fun _ => slow_runs henv hk hs F hp hm hw
    obtain ⟨hK, h6, h7⟩ := shortOK_pure hs F.hrules ho
    refine Runs.bind (rkPut_runs (e := .short r) hs ⟨σ.store.ctx, cN, usL, cvE, mI, rP, rulesE, F.hr, by rw [← hK]; exact F.hfindP, F.hlvl, hp, h6, h7⟩ _) fun _ s₁ _ hs₁ hx₁ _ => ?_
    exact short_runs henv hk hlink hs₁ (F.ext hx₁) hp hK (two h6) (rulesNeverZero_kept hs.ext h7) (decodeE_ext hx₁ hm) hw hM
  · rw [peelPisS_isSome' (mI + 1) (decCV_iff.mp F.hcv).2.2] at hp
    exact Runs.pure' hs fun ys hy _ => iota_nopeel F.hfind hp ys hy

/-- `Nat.succ` of one argument, without levels. -/
theorem succ_app {a : Nat} (h1 : M.getAppFn = .const natSuccName []) (h2 : M.getAppArgs.length = a) (ha : a = 1) : M.isNatSuccApp = true := by
  subst ha
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h2
  have h := Expr.mkAppN_getApp M
  rw [h1, hx] at h
  rw [← h]
  simp [Expr.mkAppN, Expr.isNatSuccApp]

theorem app_succ (h : M.isNatSuccApp = true) : M.getAppFn = .const natSuccName [] ∧ M.getAppArgs.length = 1 := by
  unfold Expr.isNatSuccApp at h
  split at h
  · rename_i c' a
    rw [beq_iff_eq] at h
    subst h
    refine ⟨rfl, ?_⟩
    show (Expr.mkAppN (.const natSuccName []) [a]).getAppArgs.length = 1
    rw [Expr.getAppArgs_mkAppN]; rfl
  · cases h

/-- **The iota step on the major alone.** -/
theorem iota_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hlink : ∀ {σ : RState} {n : Handle} {x : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some x → fe.findV σ.store n = some x)
    (hs : KOKL P env fe σ) (F : RecFacts P env σ.store c r cv mI rP isK rules cN usL cvE rulesE) (hm : σ.store.decodeE m = some M) (hw : M.WScoped d) :
    Runs P env fe σ (wmIotaH fe eager k d c r cv mI isK rules m) (fun st o => IotaSays eager env d mI rP cN usL M st o) := by
  have hpeel := peelPisS_isSome' (mI + 1) (decCV_iff.mp F.hcv).2.2
  have slow : Runs P env fe σ (if (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true then slowH fe eager k d c r isK rules m else pure .no)
      (fun st o => IotaSays eager env d mI rP cN usL M st o) :=
    runs_ite (fun hp => slow_runs henv hk hs F (hpeel ▸ hp) hm hw) fun hp => Runs.pure' hs fun ys hy _ => iota_nopeel F.hfind (hpeel ▸ hp) ys hy
  unfold wmIotaH
  refine Runs.get_bind ?_
  dsimp only
  cases hh : headK fe σ.store m with
  | far => exact slow
  | other => exact prep_runs henv hk hlink hs F hm hw fun hc => by rw [headK_other hs (hlink hs) hm hh] at hc; cases hc
  | ctor cj usj cvj nP nF ind =>
    have hok := headK_ok hs (hlink hs) hm hh
    obtain ⟨E, cjN, usjL, cvjE, inductN, hE, hcj, husj, -, -, hfnE, hfj⟩ := hok
    obtain rfl := decodeE_det hE hm
    have hctor : isCtorApp env E = true := by unfold isCtorApp; rw [hfnE]; dsimp only; rw [hfj]
    have hname : M3c.wkIs fe cj .natSuccName = true ↔ cjN = natSuccName := by
      rw [show M3c.wkIs fe cj .natSuccName = (cjN == natSuccName) from (beq_decodeN hs.wf hcj (hs.view.wk .natSuccName)).symm, beq_iff_eq]
    have hnum := numA_eq hs.wf hm
    dsimp only
    refine runs_ite (fun h1 => runs_ite (fun h0 => ?_) fun _ => slow) fun h1 => ?_
    · refine prep_runs henv hk hlink hs F hm hw fun _ => ?_
      have hu : usjL = [] := by
        have := lsLen_spec husj
        rw [h0] at this
        exact List.eq_nil_of_length_eq_zero (Option.some.inj this).symm
      rw [hname.mp h1.1, hu] at hfnE
      exact succ_app hfnE (hnum ▸ rfl) h1.2
    · have hns : E.isNatSuccApp = false := by
        cases hc : E.isNatSuccApp with
        | false => rfl
        | true =>
          obtain ⟨g1, g2⟩ := app_succ hc
          rw [g1] at hfnE
          simp only [Expr.const.injEq] at hfnE
          exact absurd ⟨hname.mpr hfnE.1.symm, by rw [hnum, g2]⟩ h1
      have hprep : prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE E = .ok E := prep_stands hctor fun _ => hns
      have hok := headK_ok hs (hlink hs) hm hh
      cases hq : rkRule σ r cj (numA σ.store m) with
      | some q =>
        rw [hnum] at hq
        exact Runs.pure' hs (hit_says henv hs F hm hw hok hprep hq)
      | none =>
        exact runs_ite (fun hp => ruleStep_runs henv hs F (hpeel ▸ hp) hm hw hok hprep) fun hp => Runs.pure' hs fun ys hy _ => iota_nopeel F.hfind (hpeel ▸ hp) ys hy

/-! ## The laws, together -/

/-- **The routines are the models above**, `lr` the walk that puts levels and values in at once. -/
structure RecForm (lr : Handle → Handle → Array Handle → RM Handle) (w : WmP) : Prop where
  force : w.C.force = fun A i => wmForceH lr A i
  inst : w.C.inst = fun A t e => wmInstH lr A t e
  lv : w.C.lv = fun t L => asks (wmLvH w.fe t L)
  lr : w.C.lr = lr
  iota : ∀ c r cv mI rP isK rules m, w.C.iota w.d c r (.recInfo cv mI rP isK rules) m = wmIotaH w.fe w.eager w.k w.d c r cv mI isK rules m
  iotaRec : ∀ c us cv mI rP isK rules args, w.C.iotaRec w.d c us (.recInfo cv mI rP isK rules) args =
    iotaRecH w.fe w.eager w.k w.d c us cv mI rP isK rules args.toArray
  head : w.C.head = fun p d k => wmHeadH w.fe w.C.num w.k p d k
  apps : w.C.apps = ConLecheX86.Model.Red.mkAppN
  keepHead : w.C.keepHead = fun p q => wantPut1H w.eager w.fe p q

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
theorem fnsLink_of {P env : Env} {w : WmP} {lr : Handle → Handle → Array Handle → RM Handle} (hC : RecForm lr w) (hlr : LrOK (LvE env) lr) (hG : LrG (LvE env) lr) (hR : LrRuns P env w.fe lr)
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
  lv := fun hk ht hL h => by rw [hC.lv]; exact Runs.asks (lv_runs hk.asked ht hL h)
  lr := by rw [hC.lr]; exact hR
  iota := fun hk hcv hrs hf hfP hc hr hl hm hw => by
    rw [hC.iota]
    refine fun o σ' ho => ?_
    obtain ⟨g1, g2, g3⟩ := iota_runs envwf knot link hk ⟨hcv, hrs, hf, hfP, hc, hr, hl.trans (decCV_lps_length hcv).symm⟩ hm hw o σ' ho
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
