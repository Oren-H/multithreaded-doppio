-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.StrGate
public import ConLecheX86.M4a.NatPinsLink

@[expose] public section

namespace ConLecheX86.Link.StrGate

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Model.StrGate
  ConLecheX86.Link.NatPins
open ConLecheX86.Link (noStrE)

/-! ## The gates on terms -/

/-- A substitution on terms: none, or a name and the closed term put in its place. -/
abbrev SbT := Option (Name × Expr)

/-- The substitution on a statement's term. -/
def sb0 : SbT → Expr → Expr
  | none, e => e
  | some nv, e => Expr.substConst0 nv.1 nv.2 e

/-- The substitution on a proof. -/
def sbA : SbT → Expr → Expr
  | none, e => e
  | some nv, e => Expr.substConstAll nv.1 nv.2 e

/-- A statement with the substitution applied. -/
def sbC (t : SbT) (q : CStmt) : CStmt := ⟨q.tys.map (sb0 t), q.d, sb0 t q.concl⟩

/-- The four guards of a pinned term: closed, no free variable, no level parameter, its constants stored. -/
def termOk (env : Env) (P : Expr) : Bool :=
  P.looseBVarsBounded 0 && !P.hasFvar && P.allLevelParamsDefined [] && resolves env P

/-- The guards of one certificate. -/
def teleG (env : Env) (q : CStmt) (P : Expr) : Bool :=
  termOk env P && q.tys.all (resolves env) && resolves env q.concl

/-- The guards of the certificates, over the common part of the two lists. -/
def teleGs (env : Env) (Q : List CStmt) (Ps : List Expr) : Bool := (Q.zip Ps).all fun p => teleG env p.1 p.2

/-- The checks of the certificates. -/
def teleCs (env : Env) : List CStmt → List Expr → CheckM Bool
  | [], [] => pure true
  | q :: qs, P :: Ps => do
    let tp ← (pureOps .verified).inferType env q.d (teleApplied P 0 q.tys)
    if ← (pureOps .verified).isDefEq env q.d tp q.concl then teleCs env qs Ps else pure false
  | [], _ :: _ => pure false
  | _ :: _, [] => pure false

def pinT (env : Env) (P : Expr) : Option Expr → CheckM Bool
  | none => pure true
  | some U => (pureOps .verified).isDefEq env 0 U P

def pinG (env : Env) (P : Expr) : Option Expr → Bool
  | none => true
  | some _ => termOk env P

/-- **A variant's guards** (`Q` the statements with the substitution `t` applied, `U` the stored value). -/
def varG (env : Env) (Q : List CStmt) (t : SbT) (U : Option Expr) (f : GateFld) (ps : NatOpPinSet) : Bool :=
  teleGs env Q ((f.prf ps).map (sbA t)) && (f.tps ps).all (tpOk env) && pinG env (f.pin ps) U

/-- **A variant's checks.** -/
def varT (env : Env) (Q : List CStmt) (t : SbT) (U : Option Expr) (f : GateFld) (ps : NatOpPinSet) :
    CheckM Bool := do
  if ← checkTypePins (pureOps .verified) env (f.tps ps) then
    if ← pinT env (f.pin ps) U then teleCs env Q ((f.prf ps).map (sbA t)) else pure false
  else pure false

/-- **An accepted loop over the variants**: some variant passes its guards and its checks, and every variant before
it fails a guard or answers `false`. -/
def LoopOK (env : Env) (Q : List CStmt) (t : SbT) (U : Option Expr) (f : GateFld) : List NatOpPinSet → Prop
  | [] => False
  | ps :: rest =>
    (varG env Q t U f ps = true ∧ varT env Q t U f ps = .ok true) ∨
      ((varG env Q t U f ps = true → varT env Q t U f ps = .ok false) ∧ LoopOK env Q t U f rest)

/-- What an accepted loop says of its last variant: every statement's guards hold. -/
theorem LoopOK.head {env : Env} {q : CStmt} {Q : List CStmt} {t : SbT} {U : Option Expr} {f : GateFld} :
    ∀ {pins : List NatOpPinSet}, LoopOK env (q :: Q) t U f pins → ∃ P, teleG env q P = true
  | [], h => h.elim
  | ps :: rest, h => by
    rcases h with ⟨hG, hT⟩ | ⟨-, h⟩
    · unfold varG teleGs at hG
      unfold varT at hT
      cases hp : (f.prf ps).map (sbA t) with
      | nil =>
        rw [hp] at hT
        exfalso
        revert hT
        cases checkTypePins (pureOps .verified) env (f.tps ps) with
        | error e => intro h; exact nomatch h
        | ok b =>
          cases b
          · intro h; exact nomatch h
          · cases h2 : pinT env (f.pin ps) U with
            | error e => intro h; exact nomatch h
            | ok b => cases b <;> (intro h; exact nomatch h)
      | cons P Ps =>
        rw [hp] at hG
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hG
        exact ⟨P, hG.1.1.1⟩
    · exact LoopOK.head h

theorem ofListStmts_subst (v : Expr) :
    ofListStmts.map (sbC (some (stringOfListName, v))) = teleStmts (ofListCertStmts v) := by
  rfl

theorem charStmts_subst (v : Expr) :
    charStmts.map (sbC (some (charOfNatName, v))) = teleStmts (charOfNatCertStmts v) := by
  rfl

theorem ofListBytesEq_subst (v : Expr) :
    Expr.substConst0 stringOfListName v (ofListBytesEq (.const stringOfListName [])).1 = (ofListBytesEq v).1 := by
  rfl

/-! ## The run's functions -/

/-- A substitution on handles stands for one on terms. -/
def SbDen (st : Store) : Sb → SbT → Prop
  | none, none => True
  | some cv, some nv => st.decodeN cv.1 = some nv.1 ∧ st.decodeE cv.2 = some nv.2
  | _, _ => False

theorem SbDen.ext {st st' : Store} (hx : Ext st st') : ∀ {sb : Sb} {t : SbT}, SbDen st sb t → SbDen st' sb t
  | none, none, _ => trivial
  | some _, some _, h => ⟨decodeN_ext hx h.1, decodeE_ext hx h.2⟩
  | none, some _, h => h.elim
  | some _, none, h => h.elim

/-- The stored value on handles and on terms. -/
def UDen (st : Store) : Option Handle → Option Expr → Prop
  | none, none => True
  | some u, some U => st.decodeE u = some U
  | _, _ => False

theorem UDen.ext {st st' : Store} (hx : Ext st st') : ∀ {u : Option Handle} {U : Option Expr}, UDen st u U →
    UDen st' u U
  | none, none, _ => trivial
  | some _, some _, h => decodeE_ext hx h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

/-- The stored value and the pin `P` on handles, the value on terms. -/
def UpDen (st : Store) (P : Expr) : Option (Handle × Handle) → Option Expr → Prop
  | none, none => True
  | some up, some U => st.decodeE up.1 = some U ∧ st.decodeE up.2 = some P
  | _, _ => False

theorem UpDen.ext {st st' : Store} (hx : Ext st st') {P : Expr} : ∀ {up : Option (Handle × Handle)} {U : Option Expr},
    UpDen st P up U → UpDen st' P up U
  | none, none, _ => trivial
  | some _, some _, h => ⟨decodeE_ext hx h.1, decodeE_ext hx h.2⟩
  | none, some _, h => h.elim
  | some _, none, h => h.elim

/-- A statement is scoped at its depth: a closed proof applied to its binders, and its conclusion. -/
def StmtSc (q : CStmt) : Prop :=
  (∀ P : Expr, P.hasFvar = false → Expr.WScoped q.d (teleApplied P 0 q.tys)) ∧ Expr.WScoped q.d q.concl

theorem StmtSc.of {q : CStmt} (ht : teleScopedB 0 q.tys = true) (hl : q.tys.length ≤ q.d)
    (hc : q.concl.wscopedB q.d = true) : StmtSc q :=
  ⟨fun P hP => Expr.WScoped.of_wscopedB (teleApplied_wscopedB q.tys P 0 (wscopedB_of_not_hasFvar hP) ht (by omega)),
    Expr.WScoped.of_wscopedB hc⟩

theorem termOk_closed {env : Env} {P : Expr} (h : termOk env P = true) : P.hasFvar = false := by
  simp only [termOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.2

section Machine

variable {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} {V : EnvV} {env : Env}

theorem sbH_spec (A : ArmEnv C KOK) {s s' : C.CS} {sb : Sb} {t : SbT} {h h' : Handle} {E : Expr} (hk : KOK s V env)
    (hsb : SbDen (C.store s) sb t) (hd : (C.store s).decodeE h = some E) (hr : sbH C sb h s = .ok (h', s')) :
    Step C KOK V env s s' ∧ (C.store s').decodeE h' = some (sb0 t E) := by
  match sb, t, hsb with
  | none, none, _ =>
    simp only [sbH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, hd⟩
  | some cv, some nv, hsb =>
    simp only [sbH] at hr
    exact liftG_spec A hk (fun st' hi => substConst0H_spec h (A.wf hk) hsb.1 hsb.2 hd hi) hr

/-- A statement's term: interned, then substituted. -/
theorem stH_spec (A : ArmEnv C KOK) {s s' : C.CS} {sb : Sb} {t : SbT} {h : Handle} {E : Expr} (hk : KOK s V env)
    (hsb : SbDen (C.store s) sb t) (hr : stH C sb E s = .ok (h, s')) :
    Step C KOK V env s s' ∧ (C.store s').decodeE h = some (sb0 t E) := by
  unfold stH at hr
  obtain ⟨h₀, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hd⟩ := exprH_spec A hk h₁
  obtain ⟨hs₂, hd₂⟩ := sbH_spec A hs₁.1 (hsb.ext hs₁.2) hd h₂
  exact ⟨hs₁.trans hs₂, hd₂⟩

theorem tysGuardH_spec (A : ArmEnv C KOK) {fl : LitFl} (hfl : fl = (natLitFlag env, strLitFlag env)) {sb : Sb}
    {t : SbT} :
    ∀ (Ts : List Expr) {s s' : C.CS} {b : Bool}, KOK s V env → SbDen (C.store s) sb t →
      tysGuardH C V fl sb Ts s = .ok (b, s') →
      Step C KOK V env s s' ∧ b = (Ts.map (sb0 t)).all (resolves env)
  | [], s, s', b, hk, _, hr => by
    simp only [tysGuardH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | T :: Ts, s, s', b, hk, hsb, hr => by
    simp only [tysGuardH] at hr
    obtain ⟨h, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hd⟩ := stH_spec A hk hsb h₁
    obtain ⟨b₁, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hb₁⟩ := constsResolveH_res A hs₁.1 (Den.base _ V env) hfl hd h₃
    rw [hs₂] at h₄
    simp only [List.map_cons, List.all_cons, ← hb₁]
    cases b₁
    · rw [ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨hs₁, by rw [Bool.false_and]⟩
    · rw [ite_bool_true] at h₄
      obtain ⟨hs₃, hb⟩ := tysGuardH_spec A hfl Ts hs₁.1 (hsb.ext hs₁.2) h₄
      exact ⟨hs₁.trans hs₃, by rw [hb, Bool.true_and]⟩

theorem termGuardH_res (A : ArmEnv C KOK) {fl : LitFl} (hfl : fl = (natLitFlag env, strLitFlag env)) {s s' : C.CS}
    {e : Handle} {E : Expr} {b : Bool} (hk : KOK s V env) (hd : (C.store s).decodeE e = some E)
    (hr : termGuardH C V fl e s = .ok (b, s')) : s' = s ∧ b = termOk env E := by
  unfold termGuardH at hr
  unfold termOk
  obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hb₁⟩ := closed0H_spec A hk hd h₁
  rw [hs₁] at h₂
  rw [← hb₁]
  cases b₁
  · rw [ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨rfl, by simp only [Bool.false_and]⟩
  · rw [ite_bool_true] at h₂
    obtain ⟨b₂, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hb₂⟩ := noFvarH_spec A hk hd h₃
    rw [hs₂] at h₄
    rw [← hb₂]
    cases b₂
    · rw [ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨rfl, by simp only [Bool.true_and, Bool.false_and]⟩
    · rw [ite_bool_true] at h₄
      obtain ⟨st, s₃, h₅, h₆⟩ := wm_bind h₄
      obtain ⟨hst, hs₃⟩ := getSt_ok h₅
      rw [hs₃, hst, hasLP_spec (A.wf hk) hd, ← allLevelParamsDefined_nil] at h₆
      cases hl : E.allLevelParamsDefined []
      · rw [hl, ite_bool_false] at h₆
        obtain ⟨rfl, rfl⟩ := wm_pure h₆
        exact ⟨rfl, by simp only [Bool.true_and, Bool.false_and]⟩
      · rw [hl, ite_bool_true] at h₆
        obtain ⟨hs₄, hb⟩ := constsResolveH_res A hk (Den.base _ V env) hfl hd h₆
        exact ⟨hs₄, by rw [hb]; simp only [Bool.true_and]⟩

/-- The guards of one certificate. -/
theorem teleGuardH_spec (A : ArmEnv C KOK) {fl : LitFl} (hfl : fl = (natLitFlag env, strLitFlag env)) {sb : Sb}
    {t : SbT} {q : CStmt} {p : Handle} {P : Expr} {s s' : C.CS} {b : Bool} (hk : KOK s V env)
    (hsb : SbDen (C.store s) sb t) (hp : (C.store s).decodeE p = some P)
    (hr : teleGuardH C V fl sb q p s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = teleG env (sbC t q) P := by
  unfold teleGuardH at hr
  unfold teleG sbC
  dsimp only
  obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hb₁⟩ := termGuardH_res A hfl hk hp h₁
  rw [hs₁] at h₂
  rw [← hb₁]
  cases b₁
  · rw [ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨Step.refl hk, by simp only [Bool.false_and]⟩
  · rw [ite_bool_true] at h₂
    obtain ⟨b₂, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hb₂⟩ := tysGuardH_spec A hfl q.tys hk hsb h₃
    rw [← hb₂]
    cases b₂
    · rw [ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨hs₂, by simp only [Bool.true_and, Bool.false_and]⟩
    · rw [ite_bool_true] at h₄
      obtain ⟨h, s₃, h₅, h₆⟩ := wm_bind h₄
      obtain ⟨hs₃, hd⟩ := stH_spec A hs₂.1 (hsb.ext hs₂.2) h₅
      obtain ⟨hs₄, hb⟩ := constsResolveH_res A hs₃.1 (Den.base _ V env) hfl hd h₆
      rw [hs₄]
      exact ⟨hs₂.trans hs₃, by rw [hb]; simp only [Bool.true_and]⟩

/-- The guards of the certificates. -/
theorem teleGuardsH_spec (A : ArmEnv C KOK) {fl : LitFl} (hfl : fl = (natLitFlag env, strLitFlag env)) {sb : Sb}
    {t : SbT} :
    ∀ (Q : List CStmt) (ps : List Handle) (Ps : List Expr) {s s' : C.CS} {b : Bool}, KOK s V env →
      SbDen (C.store s) sb t → (C.store s).decEs ps = some Ps → teleGuardsH C V fl sb Q ps s = .ok (b, s') →
      Step C KOK V env s s' ∧ b = teleGs env (Q.map (sbC t)) Ps
  | [], ps, Ps, s, s', b, hk, _, _, hr => by
    simp only [teleGuardsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, by simp only [teleGs, List.map_nil, List.zip_nil_left, List.all_nil]⟩
  | q :: Q, [], Ps, s, s', b, hk, _, hd, hr => by
    simp only [teleGuardsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    rw [decEs_nil_inv hd]
    exact ⟨Step.refl hk, by simp only [teleGs, List.zip_nil_right, List.all_nil]⟩
  | q :: Q, p :: ps, Ps, s, s', b, hk, hsb, hd, hr => by
    obtain ⟨P, Ps', rfl, hP, hPs⟩ := decEs_cons_inv hd
    simp only [teleGuardsH] at hr
    obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hb₁⟩ := teleGuardH_spec A hfl hk hsb hP h₁
    simp only [teleGs, List.map_cons, List.zip_cons_cons, List.all_cons, ← hb₁]
    cases b₁
    · rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hs₁, by rw [Bool.false_and]⟩
    · rw [ite_bool_true] at h₂
      obtain ⟨hs₂, hb⟩ := teleGuardsH_spec A hfl Q ps Ps' hs₁.1 (hsb.ext hs₁.2) (decEs_ext hs₁.2 hPs) h₂
      exact ⟨hs₁.trans hs₂, by rw [hb, Bool.true_and]; rfl⟩

/-- The proof applied to its binders. -/
theorem teleAppliedH_spec (A : ArmEnv C KOK) {sb : Sb} {t : SbT} :
    ∀ (Ts : List Expr) (i : Nat) {a r : Handle} {P : Expr} {s s' : C.CS}, KOK s V env → SbDen (C.store s) sb t →
      (C.store s).decodeE a = some P → teleAppliedH C sb i Ts a s = .ok (r, s') →
      Step C KOK V env s s' ∧ (C.store s').decodeE r = some (teleApplied P i (Ts.map (sb0 t)))
  | [], i, a, r, P, s, s', hk, _, ha, hr => by
    simp only [teleAppliedH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, ha⟩
  | T :: Ts, i, a, r, P, s, s', hk, hsb, ha, hr => by
    simp only [teleAppliedH] at hr
    obtain ⟨h, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hd⟩ := stH_spec A hk hsb h₁
    obtain ⟨x, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hdx⟩ := liftG_spec A hs₁.1 (fun st' hi => mkFVar_grows (A.ctx hs₁.1) (A.wf hs₁.1) hd hi) h₃
    have hs₁₂ := hs₁.trans hs₂
    obtain ⟨a', s₃, h₅, h₆⟩ := wm_bind h₄
    obtain ⟨hs₃, hda⟩ := liftG_spec A hs₂.1
      (fun st' hi => mkApp_grows (A.wf hs₂.1) (decodeE_ext hs₁₂.2 ha) hdx hi) h₅
    have hs₁₃ := hs₁₂.trans hs₃
    obtain ⟨hs₄, hdr⟩ := teleAppliedH_spec A Ts (i + 1) hs₁₃.1 (hsb.ext hs₁₃.2) hda h₆
    exact ⟨hs₁₃.trans hs₄, hdr⟩

/-- The check of one certificate: the applied proof's type, then its comparison with the conclusion. -/
theorem teleCheckH_spec (A : ArmEnv C KOK) {sb : Sb} {t : SbT} {q : CStmt} {p : Handle} {P : Expr} {s s' : C.CS}
    {b : Bool} (hk : KOK s V env) (hsb : SbDen (C.store s) sb t) (hp : (C.store s).decodeE p = some P)
    (hf : P.hasFvar = false) (hsc : StmtSc (sbC t q)) (hr : teleCheckH C V sb q p s = .ok (b, s')) :
    Step C KOK V env s s' ∧ ∃ T,
      (pureOps .verified).inferType env (sbC t q).d (teleApplied P 0 (sbC t q).tys) = .ok T ∧
      (pureOps .verified).isDefEq env (sbC t q).d T (sbC t q).concl = .ok b := by
  unfold teleCheckH at hr
  obtain ⟨a, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hda⟩ := teleAppliedH_spec A q.tys 0 hk hsb hp h₁
  obtain ⟨tp, s₂, h₃, h₄⟩ := wm_bind h₂
  obtain ⟨hk₂, hx₂, T, hdT, hwT, hinf⟩ := A.infer hs₁.1 hda (hsc.1 P hf) h₃
  have hs₁₂ : Step C KOK V env s s₂ := hs₁.trans ⟨hk₂, hx₂⟩
  obtain ⟨h, s₃, h₅, h₆⟩ := wm_bind h₄
  obtain ⟨hs₃, hdh⟩ := stH_spec A hk₂ (hsb.ext hs₁₂.2) h₅
  obtain ⟨hk₄, hx₄, hdef⟩ := A.defeq hs₃.1 (decodeE_ext hs₃.2 hdT) hdh hwT hsc.2 h₆
  exact ⟨(hs₁₂.trans hs₃).trans ⟨hk₄, hx₄⟩, T, hinf, hdef⟩

/-- The checks of the certificates, where their guards hold. -/
theorem teleChecksH_spec (A : ArmEnv C KOK) {sb : Sb} {t : SbT} :
    ∀ (Q : List CStmt) (ps : List Handle) (Ps : List Expr) {s s' : C.CS} {b : Bool}, KOK s V env →
      SbDen (C.store s) sb t → (C.store s).decEs ps = some Ps → (∀ q ∈ Q.map (sbC t), StmtSc q) →
      teleGs env (Q.map (sbC t)) Ps = true → teleChecksH C V sb Q ps s = .ok (b, s') →
      Step C KOK V env s s' ∧ teleCs env (Q.map (sbC t)) Ps = .ok b
  | [], [], Ps, s, s', b, hk, _, hd, _, _, hr => by
    simp only [teleChecksH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    rw [decEs_nil_inv hd]
    exact ⟨Step.refl hk, rfl⟩
  | [], p :: ps, Ps, s, s', b, hk, _, hd, _, _, hr => by
    obtain ⟨P, Ps', rfl, -, -⟩ := decEs_cons_inv hd
    simp only [teleChecksH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | q :: Q, [], Ps, s, s', b, hk, _, hd, _, _, hr => by
    simp only [teleChecksH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    rw [decEs_nil_inv hd]
    exact ⟨Step.refl hk, rfl⟩
  | q :: Q, p :: ps, Ps, s, s', b, hk, hsb, hd, hsc, hG, hr => by
    obtain ⟨P, Ps', rfl, hP, hPs⟩ := decEs_cons_inv hd
    simp only [teleGs, List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hG
    have hf : P.hasFvar = false := by
      have h := hG.1
      simp only [teleG, Bool.and_eq_true] at h
      exact termOk_closed h.1.1
    simp only [teleChecksH] at hr
    obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, T, hinf, hdef⟩ := teleCheckH_spec A hk hsb hP hf
      (hsc _ (List.mem_map_of_mem List.mem_cons_self)) h₁
    simp only [List.map_cons, teleCs, hinf, hdef, except_ok_bind]
    cases b₁
    · rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hs₁, rfl⟩
    · rw [ite_bool_true] at h₂
      obtain ⟨hs₂, hc⟩ := teleChecksH_spec A Q ps Ps' hs₁.1 (hsb.ext hs₁.2) (decEs_ext hs₁.2 hPs)
        (fun q' hq' => hsc q' (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hq')) hG.2 h₂
      exact ⟨hs₁.trans hs₂, hc⟩

theorem pinGuardH_spec (A : ArmEnv C KOK) {fl : LitFl} (hfl : fl = (natLitFlag env, strLitFlag env))
    {up : Option (Handle × Handle)} {U : Option Expr} {P : Expr} {s s' : C.CS} {b : Bool} (hk : KOK s V env)
    (hu : UpDen (C.store s) P up U) (hr : pinGuardH C V fl up s = .ok (b, s')) :
    s' = s ∧ b = pinG env P U := by
  match up, U, hu with
  | none, none, _ =>
    simp only [pinGuardH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨rfl, rfl⟩
  | some up, some U, hu =>
    simp only [pinGuardH] at hr
    exact termGuardH_res A hfl hk hu.2 hr

theorem pinCheckH_spec (A : ArmEnv C KOK) {up : Option (Handle × Handle)} {U : Option Expr} {P : Expr} {s s' : C.CS}
    {b : Bool} (hk : KOK s V env) (hu : UpDen (C.store s) P up U) (hU : ∀ u, U = some u → u.hasFvar = false)
    (hG : pinG env P U = true) (hr : pinCheckH C V up s = .ok (b, s')) :
    Step C KOK V env s s' ∧ pinT env P U = .ok b := by
  match up, U, hu with
  | none, none, _ =>
    simp only [pinCheckH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | some up, some U, hu =>
    simp only [pinCheckH] at hr
    obtain ⟨hk', hx, hdef⟩ := A.defeq hk hu.1 hu.2 (Expr.WScoped.of_not_hasFvar (hU U rfl))
      (Expr.WScoped.of_not_hasFvar (termOk_closed hG)) hr
    exact ⟨⟨hk', hx⟩, hdef⟩

theorem tpOk_closed {env : Env} {l : List (Name × Expr)} (h : l.all (tpOk env) = true) :
    ∀ p ∈ l, (typePinStored env p.1).hasFvar = false ∧ p.2.hasFvar = false := by
  intro p hp
  have hp' := List.all_eq_true.mp h p hp
  simp only [tpOk, Bool.and_eq_true, Bool.not_eq_true'] at hp'
  exact ⟨hp'.1.1.1.2, hp'.1.2⟩

/-- **One attempt at a variant**: where a guard fails it answers `false`; where the guards hold it answers what the
checks answer. -/
theorem gateTryH_spec (A : ArmEnv C KOK) {fl : LitFl} (hfl : fl = (natLitFlag env, strLitFlag env)) {sb : Sb}
    {t : SbT} {Q : List CStmt} {up : Option (Handle × Handle)} {U : Option Expr} {f : GateFld} {ps : NatOpPinSet}
    {tps : List (Handle × Handle)} {hs : List Handle} {s s' : C.CS} {b : Bool} (hk : KOK s V env)
    (hsb : SbDen (C.store s) sb t) (hu : UpDen (C.store s) (f.pin ps) up U)
    (hU : ∀ u, U = some u → u.hasFvar = false) (ht : Rel2 (TPRel (C.store s)) tps (f.tps ps))
    (hd : (C.store s).decEs hs = some ((f.prf ps).map (sbA t))) (hsc : ∀ q ∈ Q.map (sbC t), StmtSc q)
    (hno : ∀ p ∈ f.tps ps, noStrE p.2 = true) (hr : gateTryH C V fl sb Q up tps hs s = .ok (b, s')) :
    Step C KOK V env s s' ∧
      ((varG env (Q.map (sbC t)) t U f ps = true ∧ varT env (Q.map (sbC t)) t U f ps = .ok b) ∨
        (varG env (Q.map (sbC t)) t U f ps = false ∧ b = false)) := by
  unfold gateTryH at hr
  unfold varG varT
  obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hb₁⟩ := teleGuardsH_spec A hfl Q hs _ hk hsb hd h₁
  rw [← hb₁]
  cases b₁
  · rw [ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨hs₁, .inr ⟨by simp only [Bool.false_and], rfl⟩⟩
  rw [ite_bool_true] at h₂
  obtain ⟨b₂, s₂, h₃, h₄⟩ := wm_bind h₂
  obtain ⟨hs₂, hb₂⟩ := typePinsGuardH_spec A hfl tps _ (fun p hp => ResEq.of_noStrE (hno p hp)) hs₁.1
    (Den.base _ V env) (ht.mono (fun _ _ h => TPRel.ext hs₁.2 h)) h₃
  have hs₁₂ := hs₁.trans hs₂
  rw [← hb₂]
  cases b₂
  · rw [ite_bool_false] at h₄
    obtain ⟨rfl, rfl⟩ := wm_pure h₄
    exact ⟨hs₁₂, .inr ⟨by simp only [Bool.true_and, Bool.false_and], rfl⟩⟩
  rw [ite_bool_true] at h₄
  obtain ⟨b₃, s₃, h₅, h₆⟩ := wm_bind h₄
  obtain ⟨hs₃, hb₃⟩ := pinGuardH_spec A hfl hs₁₂.1 (hu.ext hs₁₂.2) h₅
  rw [hs₃] at h₆
  rw [← hb₃]
  cases b₃
  · rw [ite_bool_false] at h₆
    obtain ⟨rfl, rfl⟩ := wm_pure h₆
    exact ⟨hs₁₂, .inr ⟨by simp only [Bool.true_and], rfl⟩⟩
  rw [ite_bool_true] at h₆
  obtain ⟨b₄, s₄, h₇, h₈⟩ := wm_bind h₆
  obtain ⟨hs₄, hb₄⟩ := checkTypePinsH_spec A tps _ hs₁₂.1 (ht.mono (fun _ _ h => TPRel.ext hs₁₂.2 h))
    (tpOk_closed hb₂.symm) h₇
  have hs₁₄ := hs₁₂.trans hs₄
  rw [hb₄, except_ok_bind]
  cases b₄
  · rw [ite_bool_false] at h₈
    obtain ⟨rfl, rfl⟩ := wm_pure h₈
    exact ⟨hs₁₄, .inl ⟨by simp only [Bool.true_and], rfl⟩⟩
  rw [ite_bool_true] at h₈
  obtain ⟨b₅, s₅, h₉, h₁₀⟩ := wm_bind h₈
  obtain ⟨hs₅, hb₅⟩ := pinCheckH_spec A hs₁₄.1 (hu.ext hs₁₄.2) hU hb₃.symm h₉
  have hs₁₅ := hs₁₄.trans hs₅
  rw [ite_bool_true, hb₅, except_ok_bind]
  cases b₅
  · rw [ite_bool_false] at h₁₀
    obtain ⟨rfl, rfl⟩ := wm_pure h₁₀
    exact ⟨hs₁₅, .inl ⟨by simp only [Bool.true_and], rfl⟩⟩
  rw [ite_bool_true] at h₁₀
  obtain ⟨hs₆, hc⟩ := teleChecksH_spec A Q hs _ hs₁₅.1 (hsb.ext hs₁₅.2) (decEs_ext hs₁₅.2 hd) hsc hb₁.symm h₁₀
  exact ⟨hs₁₅.trans hs₆, .inl ⟨by simp only [Bool.true_and], hc⟩⟩

theorem upH_spec (A : ArmEnv C KOK) {f : GateFld} {ps : NatOpPinSet} {u : Option Handle} {U : Option Expr}
    {up : Option (Handle × Handle)} {s s' : C.CS} (hk : KOK s V env) (hu : UDen (C.store s) u U)
    (hr : upH C f ps u s = .ok (up, s')) : Step C KOK V env s s' ∧ UpDen (C.store s') (f.pin ps) up U := by
  match u, U, hu with
  | none, none, _ =>
    simp only [upH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, trivial⟩
  | some u, some U, hu =>
    simp only [upH] at hr
    obtain ⟨h, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hd⟩ := exprH_spec A hk h₁
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨hs₁, decodeE_ext hs₁.2 hu, hd⟩

theorem map_sbA_none (Es : List Expr) : Es.map (sbA none) = Es := by
  induction Es with
  | nil => rfl
  | cons E Es ih => rw [List.map_cons, ih]; rfl

theorem prfSbH_spec (A : ArmEnv C KOK) {sb : Sb} {t : SbT} {hs out : List Handle} {Es : List Expr} {s s' : C.CS}
    (hk : KOK s V env) (hsb : SbDen (C.store s) sb t) (hd : (C.store s).decEs hs = some Es)
    (hr : prfSbH C sb hs s = .ok (out, s')) :
    Step C KOK V env s s' ∧ (C.store s').decEs out = some (Es.map (sbA t)) := by
  match sb, t, hsb with
  | none, none, _ =>
    simp only [prfSbH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    rw [map_sbA_none]
    exact ⟨Step.refl hk, hd⟩
  | some cv, some nv, hsb =>
    simp only [prfSbH] at hr
    obtain ⟨hs₁, hf⟩ := lift_spec A hk
      (fun st' hi => (substConstAllListH_spec (A.wf hk) hsb.1 hsb.2 hd hi).1) hr
    exact ⟨hs₁, (substConstAllListH_spec (A.wf hk) hsb.1 hsb.2 hd hf).2⟩

/-- **The loop over the pin variants**: an accepted run is an accepted loop on terms. -/
theorem gateLoopH_spec (A : ArmEnv C KOK) {fl : LitFl} (hfl : fl = (natLitFlag env, strLitFlag env)) {sb : Sb}
    {t : SbT} {Q : List CStmt} {u : Option Handle} {U : Option Expr} {f : GateFld} {inl : Handle × Handle}
    (hU : ∀ x, U = some x → x.hasFvar = false) (hsc : ∀ q ∈ Q.map (sbC t), StmtSc q) :
    ∀ (pins : List NatOpPinSet) (k : Nat) (pst : Pins.PinSt) {s s' : C.CS} {pst' : Pins.PinSt},
      (∀ ps ∈ pins, ∀ p ∈ f.tps ps, noStrE p.2 = true) → KOK s V env → InlineOK (C.store s) inl.1 inl.2 →
      SbDen (C.store s) sb t → UDen (C.store s) u U →
      gateLoopH C V fl sb Q u f inl k pst pins s = .ok (pst', s') →
      Step C KOK V env s s' ∧ LoopOK env (Q.map (sbC t)) t U f pins
  | [], k, pst, s, s', pst', _, hk, hin, _, _, hr => by
    simp only [gateLoopH] at hr
    obtain ⟨⟨r, p⟩, s₀, h₀, h₁⟩ := wm_bind hr
    cases r <;> exact (wm_exit h₁).elim
  | ps :: rest, k, pst, s, s', pst', hno, hk, hin, hsb, hu, hr => by
    simp only [gateLoopH] at hr
    obtain ⟨⟨r, pst₁⟩, s₀, h₀, h₁⟩ := wm_bind hr
    obtain ⟨hs₀, hin₀⟩ := pnVariantW_spec A hk hin h₀
    cases r with
    | none => exact (wm_exit h₁).elim
    | some _ =>
    simp only at h₁
    obtain ⟨up, s₁, h₂, h₃⟩ := wm_bind h₁
    obtain ⟨hs₁, hup⟩ := upH_spec A hs₀.1 (hu.ext hs₀.2) h₂
    obtain ⟨tps, s₂, h₄, h₅⟩ := wm_bind h₃
    obtain ⟨hs₂, htps⟩ := typePinsInternH_spec A _ hs₁.1 h₄
    obtain ⟨hs, s₃, h₆, h₇⟩ := wm_bind h₅
    obtain ⟨hs₃, hf₃⟩ := lift_spec A hs₂.1 (fun st' hi => (internExprsT_spec (A.ctx hs₂.1) (A.wf hs₂.1) hi).1) h₆
    have hdhs := (internExprsT_spec (A.ctx hs₂.1) (A.wf hs₂.1) hf₃).2
    have hs₀₃ := ((hs₀.trans hs₁).trans hs₂).trans hs₃
    obtain ⟨sps, s₄, h₈, h₉⟩ := wm_bind h₇
    obtain ⟨hs₄, hdsps⟩ := prfSbH_spec A hs₃.1 (hsb.ext hs₀₃.2) hdhs h₈
    have hs₀₄ := hs₀₃.trans hs₄
    have hs₂₄ := hs₃.trans hs₄
    obtain ⟨b, s₅, h₁₀, h₁₁⟩ := wm_bind h₉
    obtain ⟨hs₅, hb⟩ := gateTryH_spec A hfl hs₄.1 (hsb.ext hs₀₄.2) (hup.ext (hs₂.trans hs₂₄).2) hU
      (htps.mono (fun _ _ h => TPRel.ext hs₂₄.2 h)) hdsps hsc (hno ps List.mem_cons_self) h₁₀
    have hs₀₅ := hs₀₄.trans hs₅
    cases b
    · rw [ite_bool_false] at h₁₁
      obtain ⟨hs₆, hl⟩ := gateLoopH_spec A hfl hU hsc rest (k + 1) pst₁
        (fun q hq => hno q (List.mem_cons_of_mem _ hq)) hs₅.1 (hin.ext hs₀₅.2) (hsb.ext hs₀₅.2) (hu.ext hs₀₅.2) h₁₁
      refine ⟨hs₀₅.trans hs₆, .inr ⟨fun hG => ?_, hl⟩⟩
      rcases hb with ⟨-, hT⟩ | ⟨hG', -⟩
      · exact hT
      · rw [hG'] at hG; exact nomatch hG
    · rw [ite_bool_true] at h₁₁
      obtain ⟨-, rfl⟩ := wm_pure h₁₁
      rcases hb with hb | ⟨-, hb⟩
      · exact ⟨hs₀₅, .inl hb⟩
      · exact nomatch hb

end Machine

/-! ## con-leche's loops -/

/-- The two resolutions of a list of terms. -/
theorem all_resEq {env : Env} : ∀ {l : List Expr}, (∀ e ∈ l, ResEq env e) →
    l.all (resolves env) = l.all (·.constsResolve env)
  | [], _ => rfl
  | e :: l, h => by
    rw [List.all_cons, List.all_cons, all_resEq (fun x hx => h x (List.mem_cons_of_mem _ hx)), h e List.mem_cons_self]

theorem termOk_eq {env : Env} {P : Expr} (h : ResEq env P) :
    termOk env P = (P.looseBVarsBounded 0 && !P.hasFvar && P.allLevelParamsDefined [] && P.constsResolve env) := by
  unfold termOk
  rw [h]

/-- The two resolutions agree on a statement's terms. -/
def StmtEq (env : Env) (q : CStmt) : Prop := (∀ T ∈ q.tys, ResEq env T) ∧ ResEq env q.concl

/-- The statements hold no string literal. -/
def StmtNoStr (q : CStmt) : Prop := (∀ T ∈ q.tys, noStrE T = true) ∧ noStrE q.concl = true

/-- A resolved value in the name's place keeps the two resolutions equal. -/
theorem StmtNoStr.subst {env : Env} {N : Name} {v : Expr} (hv : resolves env v = true) {q : CStmt} (h : StmtNoStr q) :
    StmtEq env (sbC (some (N, v)) q) := by
  refine ⟨fun T hT => ?_, ResEq.substConst0 hv h.2⟩
  obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
  exact ResEq.substConst0 hv (h.1 T' hT')

theorem StmtNoStr.eq {env : Env} {q : CStmt} (h : StmtNoStr q) : StmtEq env q :=
  ⟨fun T hT => .of_noStrE (h.1 T hT), .of_noStrE h.2⟩

theorem loop_ok {env : Env} {Q : List CStmt} {t : SbT} {U : Option Expr} {f : GateFld} {G : NatOpPinSet → Bool}
    {T : NatOpPinSet → CheckM Bool} {L : List NatOpPinSet → List String → CheckM Unit}
    {r₁ r₂ : NatOpPinSet → String}
    (hL : ∀ ps rest tried, L (ps :: rest) tried =
      if G ps then do if ← T ps then pure () else L rest (tried ++ [r₁ ps]) else L rest (tried ++ [r₂ ps])) :
    ∀ (pins : List NatOpPinSet) (tried : List String),
      (∀ ps ∈ pins, G ps = varG env Q t U f ps ∧ (G ps = true → T ps = varT env Q t U f ps)) →
      LoopOK env Q t U f pins → L pins tried = .ok ()
  | [], _, _, h => h.elim
  | ps :: rest, tried, hGT, h => by
    obtain ⟨hG, hT⟩ := hGT ps List.mem_cons_self
    have hrest := fun tr hl => loop_ok hL rest tr (fun q hq => hGT q (List.mem_cons_of_mem _ hq)) hl
    rw [hL]
    rcases h with ⟨hg, ht⟩ | ⟨ht, hl⟩
    · rw [← hG] at hg
      rw [hT hg, ht, hg, ite_bool_true, except_ok_bind, ite_bool_true]
      rfl
    · cases hg : G ps
      · rw [ite_bool_false]
        exact hrest _ hl
      · rw [hT hg, ht (hG.symm.trans hg), ite_bool_true, except_ok_bind, ite_bool_false]
        exact hrest _ hl

/-! ### The certificates over a list of binder types -/

/-- The guards of con-leche's telescope certificates. -/
theorem teleGs_tele {env : Env} : ∀ (l : List (List Expr × Expr)) (Ps : List Expr),
    (∀ q ∈ teleStmts l, StmtEq env q) → (∀ P ∈ Ps, ResEq env P) →
    (l.zip Ps).all (fun p => teleCertGuard env p.1.1 p.1.2 p.2) = teleGs env (teleStmts l) Ps
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | q :: l, P :: Ps, hq, hP => by
    have h₀ := hq _ (List.mem_map_of_mem List.mem_cons_self)
    have ih := teleGs_tele l Ps (fun x hx => hq x (List.mem_cons_of_mem _ hx))
      (fun x hx => hP x (List.mem_cons_of_mem _ hx))
    have hg : teleCertGuard env q.1 q.2 P = teleG env ⟨q.1, q.1.length, q.2⟩ P := by
      unfold teleCertGuard teleG
      rw [termOk_eq (hP P List.mem_cons_self), all_resEq h₀.1, h₀.2]
    unfold teleGs at ih ⊢
    rw [List.zip_cons_cons, List.all_cons, ih, hg]
    rfl

/-- con-leche checks each certificate's guard again inside its loop; where all hold, what is left are the checks. -/
theorem teleCs_tele {env : Env} : ∀ (l : List (List Expr × Expr)) (Ps : List Expr),
    (l.zip Ps).all (fun p => teleCertGuard env p.1.1 p.1.2 p.2) = true →
    checkTeleCerts (pureOps .verified) env l Ps = teleCs env (teleStmts l) Ps
  | [], [], _ => rfl
  | [], _ :: _, _ => by simp only [checkTeleCerts]; rfl
  | _ :: _, [], _ => by simp only [checkTeleCerts]; rfl
  | (tys, concl) :: l, P :: Ps, h => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have ih := teleCs_tele l Ps h.2
    have hg : teleCertGuard env tys concl P = true := h.1
    simp only [checkTeleCerts, hg, ↓reduceIte, ih]
    rfl

/-! ### The UTF-8 certificates -/

/-- One statement of the UTF-8 certificates, with its two variables as its first binders. -/
def strC (q : Nat × List Expr × Expr) : CStmt :=
  ⟨if q.1 = 0 then [] else .const natName [] :: .app (.const listName [.zero]) (.const uint8Name []) :: q.2.1, 4,
    q.2.2⟩

/-- The forms of the UTF-8 certificates' statements: no variables and no hypotheses, or one or two hypotheses. -/
def strForm (q : Nat × List Expr × Expr) : Bool :=
  if q.1 = 0 then q.2.1.isEmpty else q.2.1.length == 1 || q.2.1.length == 2

theorem strCertStmts_form : ∀ q ∈ strCertStmts, strForm q = true := by decide +kernel

/-- con-leche's applied proof is the proof applied to all its binders. -/
theorem strCertApplied_eq {q : Nat × List Expr × Expr} (h : strForm q = true) (P : Expr) :
    strCertApplied P q.1 q.2.1 = teleApplied P 0 (strC q).tys := by
  obtain ⟨n, hyps, concl⟩ := q
  unfold strForm at h
  unfold strCertApplied strC
  dsimp only at h ⊢
  split
  · rfl
  · next hn =>
    rw [ite_eq_right hn] at h
    match hyps, h with
    | [_], _ => rfl
    | [_, _], _ => rfl

theorem strCertGuard_eq {env : Env} (hN : resolves env (.const natName []) = true)
    (hL : resolves env (.app (.const listName [.zero]) (.const uint8Name [])) = true) {q : Nat × List Expr × Expr}
    (h : strForm q = true) (hq : StmtEq env (strC q)) {P : Expr} (hP : ResEq env P) :
    strCertGuard env q.2.1 q.2.2 P = teleG env (strC q) P := by
  obtain ⟨n, hyps, concl⟩ := q
  unfold strForm at h
  unfold strCertGuard teleG
  rw [termOk_eq hP, all_resEq hq.1, hq.2]
  unfold strC
  dsimp only at h ⊢
  split at h
  · next hn =>
    rw [ite_eq_left hn, List.isEmpty_iff.mp h]
  · next hn =>
    rw [ite_eq_right hn, List.all_cons, List.all_cons, constsResolve_of_resolves hN, constsResolve_of_resolves hL,
      Bool.true_and, Bool.true_and]

/-- The guards of con-leche's UTF-8 certificates; con-leche leaves out the two variables' types, whose constants are
stored. -/
theorem teleGs_str {env : Env} (hN : resolves env (.const natName []) = true)
    (hL : resolves env (.app (.const listName [.zero]) (.const uint8Name [])) = true) :
    ∀ (l : List (Nat × List Expr × Expr)) (Ps : List Expr), (∀ q ∈ l, strForm q = true) →
      (∀ q ∈ l, StmtEq env (strC q)) → (∀ P ∈ Ps, ResEq env P) →
      (l.zip Ps).all (fun p => strCertGuard env p.1.2.1 p.1.2.2 p.2) = teleGs env (l.map strC) Ps
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | q :: l, P :: Ps, hf, hq, hP => by
    have ih := teleGs_str hN hL l Ps (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx => hq x (List.mem_cons_of_mem _ hx)) (fun x hx => hP x (List.mem_cons_of_mem _ hx))
    have hg := strCertGuard_eq hN hL (hf q List.mem_cons_self) (hq q List.mem_cons_self) (hP P List.mem_cons_self)
    unfold teleGs at ih ⊢
    rw [List.zip_cons_cons, List.all_cons, ih, hg]
    rfl

/-- The checks of con-leche's UTF-8 certificates, where their guards hold. -/
theorem teleCs_str {env : Env} : ∀ (l : List (Nat × List Expr × Expr)) (Ps : List Expr),
    (∀ q ∈ l, strForm q = true) → (l.zip Ps).all (fun p => strCertGuard env p.1.2.1 p.1.2.2 p.2) = true →
    checkStrCerts (pureOps .verified) env l Ps = teleCs env (l.map strC) Ps
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => by simp only [checkStrCerts]; rfl
  | _ :: _, [], _, _ => by simp only [checkStrCerts]; rfl
  | (n, hyps, concl) :: l, P :: Ps, hf, h => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have ih := teleCs_str l Ps (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h.2
    have hg : strCertGuard env hyps concl P = true := h.1
    have ha := strCertApplied_eq (hf _ List.mem_cons_self) P
    dsimp only at ha
    simp only [checkStrCerts, hg, ↓reduceIte, ih, ha]
    rfl

theorem and_shape (a b c d e f : Bool) : (a && b && c && d && e && f) = (a && b && (c && d && e && f)) := by
  simp only [Bool.and_assoc]

theorem strStmts_eq : strStmts = strCertStmts.map strC := rfl

/-- `StmtNoStr` as a test. -/
def stmtOk (q : CStmt) : Bool :=
  q.tys.all noStrE && noStrE q.concl

theorem StmtNoStr.of_ok {q : CStmt} (h : stmtOk q = true) : StmtNoStr q := by
  simp only [stmtOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem strStmts_ok : ∀ q ∈ strStmts, stmtOk q = true := by decide +kernel
theorem ofListStmts_ok : ∀ q ∈ ofListStmts, stmtOk q = true := by decide +kernel
theorem charStmts_ok : ∀ q ∈ charStmts, stmtOk q = true := by decide +kernel

theorem strStmts_sc : ∀ q ∈ strStmts, StmtSc q := by
  intro q hq
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hq
  have hw := strCertStmts_wscopedB st hst
  refine ⟨fun P hP => ?_, Expr.WScoped.of_wscopedB hw.2⟩
  have h := strCertApplied_wscopedB (vars := st.1) hP hw.1
  rw [strCertApplied_eq (strCertStmts_form st hst)] at h
  exact Expr.WScoped.of_wscopedB h

theorem teleStmts_sc {l : List (List Expr × Expr)}
    (h : ∀ st ∈ l, teleScopedB 0 st.1 = true ∧ st.2.wscopedB st.1.length = true) : ∀ q ∈ teleStmts l, StmtSc q := by
  intro q hq
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hq
  exact .of (h st hst).1 (Nat.le_refl _) (h st hst).2

theorem map_sbC_none (Q : List CStmt) : Q.map (sbC none) = Q := by
  have h0 : ∀ l : List Expr, l.map (sb0 none) = l := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, ih]; rfl
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    rw [List.map_cons, ih]
    unfold sbC
    rw [h0]
    rfl

theorem PinNoStr.mem_proofs {ps : NatOpPinSet} (h : PinNoStr ps) {e : Expr}
    (he : e ∈ ps.stringProofs ∨ e ∈ ps.ofListProofs ∨ e ∈ ps.charOfNatProofs) : noStrE e = true := by
  apply h
  unfold pinTerms
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rcases he with he | he | he <;> simp only [List.mem_append, he, true_or, or_true]

theorem PinNoStr.mem_typePins {ps : NatOpPinSet} (h : PinNoStr ps) {p : Name × Expr}
    (hp : p ∈ ps.stringTypePins ∨ p ∈ ps.ofListTypePins ∨ p ∈ ps.charOfNatTypePins) : noStrE p.2 = true := by
  apply h
  unfold pinTerms
  refine List.mem_append_right _ (List.mem_map_of_mem ?_)
  rcases hp with hp | hp | hp <;> simp only [List.mem_append, hp, true_or, or_true]

theorem PinNoStr.stringPin {ps : NatOpPinSet} (h : PinNoStr ps) : noStrE ps.stringPin = true := by
  apply h
  unfold pinTerms
  simp only [List.cons_append, List.mem_cons, true_or, or_true]

theorem PinNoStr.ofListPin {ps : NatOpPinSet} (h : PinNoStr ps) : noStrE ps.ofListPin = true := by
  apply h
  unfold pinTerms
  simp only [List.cons_append, List.mem_cons, true_or, or_true]

/-- **con-leche's loop of the UTF-8 certificates**, from the loop on terms. -/
theorem checkStrCertLoop_ok {env : Env} (hN : resolves env (.const natName []) = true)
    (hL : resolves env (.app (.const listName [.zero]) (.const uint8Name [])) = true) {pins : List NatOpPinSet}
    (hpins : PinsNoStr pins) (h : LoopOK env strStmts none (some (utf8EncodeStored env)) strFld pins) :
    checkStrCertLoop (pureOps .verified) env pins [] = .ok () := by
  refine loop_ok (L := checkStrCertLoop (pureOps .verified) env) (G := strPinGuard env)
    (T := checkStrCertsAt (pureOps .verified) env)
    (r₁ := fun ps => s!"{ps.toolchain}: a type pin, the pin or a certificate failed")
    (r₂ := fun ps => s!"{ps.toolchain}: certificate ground constants absent") (fun _ _ _ => rfl) pins [] ?_ h
  intro ps hps
  have hno := hpins ps hps
  have hstm : ∀ q ∈ strCertStmts, StmtEq env (strC q) := fun q hq =>
    (StmtNoStr.of_ok (strStmts_ok _ (List.mem_map_of_mem hq))).eq
  have hz := teleGs_str hN hL strCertStmts ps.stringProofs strCertStmts_form hstm
    (fun P hP => .of_noStrE (PinNoStr.mem_proofs hno (.inl hP)))
  refine ⟨?_, fun hG => ?_⟩
  · unfold strPinGuard varG pinG
    dsimp only [strFld]
    rw [map_sbA_none, strStmts_eq, hz, termOk_eq (.of_noStrE (PinNoStr.stringPin hno))]
    exact and_shape _ _ _ _ _ _
  · have hG' : (strCertStmts.zip ps.stringProofs).all (fun p => strCertGuard env p.1.2.1 p.1.2.2 p.2) = true := by
      simp only [strPinGuard, Bool.and_eq_true] at hG
      exact hG.1.1.1.1.1
    unfold checkStrCertsAt varT pinT
    dsimp only [strFld]
    rw [map_sbA_none, strStmts_eq, teleCs_str strCertStmts _ strCertStmts_form hG']

/-- The first statement of a list of telescope certificates holds the value: where its guards hold, `v` resolves. -/
theorem ofList_value_resolves {env : Env} {v P : Expr} {q : CStmt} {Q : List CStmt}
    (hQ : teleStmts (ofListCertStmts v) = q :: Q) (h : teleG env q P = true) : resolves env v = true := by
  have hq : q = ⟨_, _, _⟩ := (List.cons.inj hQ).1.symm
  subst hq
  simp only [teleG, resolves, Bool.and_eq_true] at h
  exact h.2.1.2.1

theorem char_value_resolves {env : Env} {v P : Expr} {q : CStmt} {Q : List CStmt}
    (hQ : teleStmts (charOfNatCertStmts v) = q :: Q) (h : teleG env q P = true) : resolves env v = true := by
  have hq : q = ⟨_, _, _⟩ := (List.cons.inj hQ).1.symm
  subst hq
  simp only [teleG, resolves, charCode, Bool.and_eq_true] at h
  exact h.2.1.2.2.2.2.2.1

theorem ResEq.proofs {env : Env} {N : Name} {v : Expr} (hv : resolves env v = true) {l : List Expr}
    (h : ∀ P ∈ l, noStrE P = true) : ∀ P ∈ l.map (Expr.substConstAll N v), ResEq env P := by
  intro P hP
  obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hP
  exact .substConstAll hv (h P' hP')

/-- **con-leche's loop at `String.ofList`**, from the loop on terms. -/
theorem checkOfListLoop_ofList {env : Env} {v : Expr} {pins : List NatOpPinSet} (hpins : PinsNoStr pins)
    (h : LoopOK env (ofListStmts.map (sbC (some (stringOfListName, v)))) (some (stringOfListName, v))
      (some (utf8EncodeStored env)) ofListFld pins) :
    checkOfListLoop (pureOps .verified) env stringOfListName v pins [] = .ok () := by
  have hv : resolves env v = true := by
    rw [ofListStmts_subst] at h
    obtain ⟨q, Q, hQ⟩ : ∃ q Q, teleStmts (ofListCertStmts v) = q :: Q := ⟨_, _, rfl⟩
    rw [hQ] at h
    obtain ⟨P, hP⟩ := h.head
    exact ofList_value_resolves hQ hP
  have hstm : ∀ q ∈ teleStmts (ofListCertStmts v), StmtEq env q := by
    rw [← ofListStmts_subst]
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact (StmtNoStr.of_ok (ofListStmts_ok q' hq')).subst hv
  rw [ofListStmts_subst] at h
  refine loop_ok (L := checkOfListLoop (pureOps .verified) env stringOfListName v)
    (G := ofListPinGuard env stringOfListName v) (T := checkOfListCertsAt (pureOps .verified) env stringOfListName v)
    (r₁ := fun ps => s!"{ps.toolchain}: a type pin, the pin or a certificate failed")
    (r₂ := fun ps => s!"{ps.toolchain}: certificate ground constants absent") (fun _ _ _ => rfl) pins [] ?_ h
  intro ps hps
  have hno := hpins ps hps
  have hz := teleGs_tele (ofListCertStmts v) (ps.ofListProofs.map (Expr.substConstAll stringOfListName v)) hstm
    (ResEq.proofs hv (fun P hP => PinNoStr.mem_proofs hno (.inr (.inl hP))))
  refine ⟨?_, fun hG => ?_⟩
  · unfold ofListPinGuard varG pinG ofListCertStmtsAt ofListProofsAt ofListProofsOf ofListTypePinsOf
    simp only [↓reduceIte]
    rw [hz, ← termOk_eq (.of_noStrE (PinNoStr.ofListPin hno))]
    rfl
  · have hG' : ((ofListCertStmts v).zip (ps.ofListProofs.map (Expr.substConstAll stringOfListName v))).all
        (fun p => teleCertGuard env p.1.1 p.1.2 p.2) = true := by
      simp only [ofListPinGuard, ofListCertStmtsAt, ofListProofsAt, ofListProofsOf, ↓reduceIte, Bool.and_eq_true] at hG
      exact hG.1.1
    unfold checkOfListCertsAt varT pinT ofListCertStmtsAt ofListProofsAt ofListProofsOf ofListTypePinsOf
    simp only [↓reduceIte]
    rw [teleCs_tele _ _ hG']
    rfl

theorem charOfNat_ne : ¬ charOfNatName = stringOfListName := by decide

/-- **con-leche's loop at `Char.ofNat`**, from the loop on terms. -/
theorem checkOfListLoop_char {env : Env} {v : Expr} {pins : List NatOpPinSet} (hpins : PinsNoStr pins)
    (h : LoopOK env (charStmts.map (sbC (some (charOfNatName, v)))) (some (charOfNatName, v)) none charFld pins) :
    checkOfListLoop (pureOps .verified) env charOfNatName v pins [] = .ok () := by
  have hv : resolves env v = true := by
    rw [charStmts_subst] at h
    obtain ⟨q, Q, hQ⟩ : ∃ q Q, teleStmts (charOfNatCertStmts v) = q :: Q := ⟨_, _, rfl⟩
    rw [hQ] at h
    obtain ⟨P, hP⟩ := h.head
    exact char_value_resolves hQ hP
  have hstm : ∀ q ∈ teleStmts (charOfNatCertStmts v), StmtEq env q := by
    rw [← charStmts_subst]
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact (StmtNoStr.of_ok (charStmts_ok q' hq')).subst hv
  rw [charStmts_subst] at h
  refine loop_ok (L := checkOfListLoop (pureOps .verified) env charOfNatName v)
    (G := ofListPinGuard env charOfNatName v) (T := checkOfListCertsAt (pureOps .verified) env charOfNatName v)
    (r₁ := fun ps => s!"{ps.toolchain}: a type pin, the pin or a certificate failed")
    (r₂ := fun ps => s!"{ps.toolchain}: certificate ground constants absent") (fun _ _ _ => rfl) pins [] ?_ h
  intro ps hps
  have hno := hpins ps hps
  have hz := teleGs_tele (charOfNatCertStmts v) (ps.charOfNatProofs.map (Expr.substConstAll charOfNatName v)) hstm
    (ResEq.proofs hv (fun P hP => PinNoStr.mem_proofs hno (.inr (.inr hP))))
  refine ⟨?_, fun hG => ?_⟩
  · unfold ofListPinGuard varG pinG ofListCertStmtsAt ofListProofsAt ofListProofsOf ofListTypePinsOf
    simp only [ite_eq_right charOfNat_ne]
    rw [hz]
    rfl
  · have hG' : ((charOfNatCertStmts v).zip (ps.charOfNatProofs.map (Expr.substConstAll charOfNatName v))).all
        (fun p => teleCertGuard env p.1.1 p.1.2 p.2) = true := by
      simp only [ofListPinGuard, ofListCertStmtsAt, ofListProofsAt, ofListProofsOf, ite_eq_right charOfNat_ne,
        Bool.and_eq_true] at hG
      exact hG.1.1
    unfold checkOfListCertsAt varT pinT ofListCertStmtsAt ofListProofsAt ofListProofsOf ofListTypePinsOf
    simp only [ite_eq_right charOfNat_ne]
    rw [teleCs_tele _ _ hG']
    rfl

end ConLecheX86.Link.StrGate

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Model.StrGate
  ConLecheX86.Link.NatPins ConLecheX86.Link.StrGate

/-! ## The gates -/

section Gates

variable {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} {V : EnvV} {env : Env}

/-- The stored value of `List.utf8Encode`, where the view has it as a definition. -/
theorem utf8StoredH_spec (A : ArmEnv C KOK) {s s' : C.CS} {u : Handle} (hk : KOK s V env)
    (hr : utf8StoredH C V s = .ok (some u, s')) :
    Step C KOK V env s s' ∧ (C.store s').decodeE u = some (utf8EncodeStored env) := by
  unfold utf8StoredH at hr
  obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ho⟩ := findN_spec A hk (Den.base _ V env) h₁
  match o, ho with
  | none, _ => exact nomatch (wm_pure h₂).1
  | some c, ho =>
    cases hf : env.find? listUtf8EncodeName with
    | none => rw [hf] at ho; exact ho.elim
    | some ci =>
      rw [hf] at ho
      cases c with
      | defnInfo v x hh =>
        obtain ⟨hx, rfl⟩ := wm_pure h₂
        cases hx
        obtain ⟨cv', e', rfl, -, hx'⟩ := decCI_defn ho
        refine ⟨hs₁, ?_⟩
        unfold utf8EncodeStored
        rw [hf]
        exact hx'
      | _ => exact nomatch (wm_pure h₂).1

/-- The certificates' environment has the constants of the two variables' types. -/
theorem binders_resolve {env : Env} (h : strCertEnvGuard env = true) :
    resolves env (.const natName []) = true ∧
      resolves env (.app (.const listName [.zero]) (.const uint8Name [])) = true := by
  simp only [strCertEnvGuard, Bool.and_eq_true] at h
  have hb := byteLitStored_iff.mp (byteLitStored_of_supported h.1.1.1)
  exact ⟨hb.1, by simp only [resolves, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, Bool.and_self]⟩

theorem strCertPinH_link (A : ArmEnv C KOK) {pins : List NatOpPinSet} {pst pst' : Pins.PinSt} {inl : Handle × Handle}
    {s s' : C.CS} (henv : EnvWF env) (hk : KOK s V env) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hpins : PinsNoStr pins) (hrun : strCertPinH C pins pst inl V s = .ok (pst', s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧ checkStrCertPin (pureOps .verified) pins env = .ok () := by
  unfold strCertPinH at hrun
  obtain ⟨g, s₁, h₁, h₂⟩ := wm_bind hrun
  rw [envTestH_eq (A.envOK hk)] at h₁
  simp only [Except.ok.injEq, Prod.mk.injEq] at h₁
  obtain ⟨hg, rfl⟩ := h₁
  unfold checkStrCertPin
  cases g
  · rw [ite_bool_false] at h₂
    exact (wm_exit h₂).elim
  rw [ite_bool_true] at h₂
  obtain ⟨o, s₂, h₃, h₄⟩ := wm_bind h₂
  cases o with
  | none => exact (wm_exit h₄).elim
  | some u =>
    obtain ⟨hs₂, hu⟩ := utf8StoredH_spec A hk h₃
    dsimp only at h₄
    obtain ⟨fl, s₃, h₅, h₆⟩ := wm_bind h₄
    obtain ⟨hs₃, hfl⟩ := litFlagsH_spec A hs₂.1 (Den.base _ V env) h₅
    have hs₁₃ := hs₂.trans hs₃
    obtain ⟨hs₄, hl⟩ := gateLoopH_spec A hfl (sb := none) (t := none) (Q := strStmts) (u := some u)
      (U := some (utf8EncodeStored env)) (f := strFld)
      (fun x hx => by cases hx; exact Cached.utf8EncodeStored_hasFvar henv)
      (by rw [map_sbC_none]; exact strStmts_sc) pins 0 pst
      (fun ps hps p hp => PinNoStr.mem_typePins (hpins ps hps) (.inl hp)) hs₁₃.1 (hin.ext hs₁₃.2) trivial
      (decodeE_ext hs₃.2 hu) h₆
    rw [map_sbC_none] at hl
    have hs := hs₁₃.trans hs₄
    refine ⟨hs.1, hs.2, ?_⟩
    obtain ⟨hN, hL⟩ := binders_resolve hg
    rw [hg]
    exact checkStrCertLoop_ok hN hL hpins hl

theorem ofListGateH_spec (A : ArmEnv C KOK) {pins : List NatOpPinSet} {pst pst' : Pins.PinSt} {inl : Handle × Handle}
    {s s' : C.CS} {ci : CInfoH} {c : Handle} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (henv : EnvWF env) (hk : KOK s V env) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hci : (C.store s).decCI ci = some (.defnInfo cv value hint)) (hc : (C.store s).decodeN c = some cv.name)
    (hN : cv.name ∈ ofListGateNames) (hvf : value.hasFvar = false) (hpins : PinsNoStr pins)
    (hrun : ofListGateH C pins pst inl V ci c s = .ok (pst', s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      checkOfListGate (pureOps .verified) pins env ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name =
        .ok () := by
  unfold ofListGateH at hrun
  obtain ⟨N, s₀, h₀, h₁⟩ := wm_bind hrun
  obtain ⟨hcN, hs₀⟩ := nameOf_ok h₀
  rw [hc] at hcN
  obtain ⟨rfl⟩ := Option.some.inj hcN
  rw [hs₀] at h₁
  have hD₂ : Den (C.store s) V env (V.pushOvl ci) ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ :=
    .inr ⟨ci, _, rfl, rfl, hci⟩
  obtain ⟨g, s₁, h₂, h₃⟩ := wm_bind h₁
  have hg : ofListEnvOk env ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name = g ∧ s = s₁ := by
    unfold ofListEnvH at h₂
    rw [(A.envOK hk).decode, (hD₂.envOK (A.wf hk) (A.envOK hk)).decode] at h₂
    simp only [Except.ok.injEq, Prod.mk.injEq] at h₂
    exact h₂
  obtain ⟨hg, rfl⟩ := hg
  have hfind := find?_cons_self (.defnInfo cv value hint) env
  simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hfind
  unfold checkOfListGate
  rw [ite_eq_left (List.contains_iff_mem.mpr hN), hg]
  cases g
  · rw [ite_bool_false] at h₃
    exact (wm_exit h₃).elim
  rw [ite_bool_true] at h₃
  obtain ⟨o, s₂, h₄, h₅⟩ := wm_bind h₃
  obtain ⟨hs₂, ho⟩ := findHd_spec A hk hD₂ hc h₄
  rw [hs₂] at h₅
  rw [hfind] at ho ⊢
  match o, ho with
  | none, h => exact h.elim
  | some c', hc' =>
    have htag := decCI_tag hc'
    cases c' <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | skip
    case defnInfo v' x' hh' =>
    obtain ⟨cv', e', heq, -, hx'⟩ := decCI_defn hc'
    simp only [ConstantInfo.defnInfo.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    dsimp only at h₅ ⊢
    obtain ⟨fl, s₃, h₆, h₇⟩ := wm_bind h₅
    obtain ⟨hs₃, hfl⟩ := litFlagsH_spec A hk (Den.base _ V env) h₆
    have hsb : SbDen (C.store s₃) (some (c, x')) (some (cv.name, value)) :=
      ⟨decodeN_ext hs₃.2 hc, decodeE_ext hs₃.2 hx'⟩
    have hcase : cv.name = stringOfListName ∨ cv.name = charOfNatName := by
      simpa only [ofListGateNames, List.mem_cons, List.not_mem_nil, or_false] using hN
    rcases hcase with hO | hC
    · rw [ite_eq_left hO] at h₇
      rw [hO] at hsb ⊢
      obtain ⟨o, s₄, h₈, h₉⟩ := wm_bind h₇
      cases o with
      | none => exact (wm_exit h₉).elim
      | some u =>
        obtain ⟨hs₄, hu⟩ := utf8StoredH_spec A hs₃.1 h₈
        have hs₀₄ := hs₃.trans hs₄
        dsimp only at h₉
        obtain ⟨l, s₅, h₁₀, h₁₁⟩ := wm_bind h₉
        obtain ⟨hs₅, hdl⟩ := stH_spec A hs₄.1 (hsb.ext hs₄.2) h₁₀
        obtain ⟨r, s₆, h₁₂, h₁₃⟩ := wm_bind h₁₁
        obtain ⟨hs₆, hdr⟩ := exprH_spec A hs₅.1 h₁₂
        obtain ⟨b, s₇, h₁₄, h₁₅⟩ := wm_bind h₁₃
        have hw := Cached.ofListBytesEq_wscoped hvf
        obtain ⟨hk₇, hx₇, hdef⟩ := A.defeq (ea := (ofListBytesEq value).1) (eb := (ofListBytesEq value).2) hs₆.1
          (decodeE_ext hs₆.2 hdl) hdr hw.1 hw.2 h₁₄
        have hs₄₇ : Step C KOK V env s₄ s₇ := (hs₅.trans hs₆).trans ⟨hk₇, hx₇⟩
        have hs₀₇ := hs₀₄.trans hs₄₇
        cases b
        · rw [ite_bool_false] at h₁₅
          exact (wm_exit h₁₅).elim
        rw [ite_bool_true] at h₁₅
        obtain ⟨hs₈, hl⟩ := gateLoopH_spec A hfl (Q := ofListStmts) (u := some u)
          (U := some (utf8EncodeStored env)) (f := ofListFld)
          (fun x hx => by cases hx; exact Cached.utf8EncodeStored_hasFvar henv)
          (by rw [ofListStmts_subst]; exact teleStmts_sc (ofListCertStmts_wscopedB hvf)) pins 0 pst
          (fun ps hps p hp => PinNoStr.mem_typePins (hpins ps hps) (.inr (.inl hp))) hk₇ (hin.ext hs₀₇.2)
          (hsb.ext (hs₄.trans hs₄₇).2) (decodeE_ext hs₄₇.2 hu) h₁₅
        have hs := hs₀₇.trans hs₈
        refine ⟨hs.1, hs.2, ?_⟩
        rw [ite_eq_left rfl, hdef]
        exact checkOfListLoop_ofList hpins hl
    · have hne : ¬ cv.name = stringOfListName := by rw [hC]; exact charOfNat_ne
      rw [ite_eq_right hne] at h₇ ⊢
      rw [hC] at hsb ⊢
      obtain ⟨hs₄, hl⟩ := gateLoopH_spec A hfl (Q := charStmts) (u := none) (U := none) (f := charFld)
        (fun x hx => nomatch hx) (by rw [charStmts_subst]; exact teleStmts_sc (charOfNatCertStmts_wscopedB hvf))
        pins 0 pst
        (fun ps hps p hp => PinNoStr.mem_typePins (hpins ps hps) (.inr (.inr hp))) hs₃.1 (hin.ext hs₃.2) hsb trivial h₇
      have hs := hs₃.trans hs₄
      exact ⟨hs.1, hs.2, checkOfListLoop_char hpins hl⟩

end Gates

theorem ofListGateH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK) {V : EnvV} {env : Env}
    {pins : List NatOpPinSet} {pst pst' : Pins.PinSt} {inl : Handle × Handle} {s s' : C.CS} {ci : CInfoH} {c : Handle}
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (henv : EnvWF env) (hk : KOK s V env) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hci : (C.store s).decCI ci = some (.defnInfo cv value hint)) (hc : (C.store s).decodeN c = some cv.name)
    (hN : cv.name ∈ ofListGateNames) (hvf : value.hasFvar = false) (_hvr : resolves env value = true)
    (hpins : PinsNoStr pins) (hrun : ofListGateH C pins pst inl V ci c s = .ok (pst', s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      checkOfListGate (pureOps .verified) pins env ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name =
        .ok () :=
  ofListGateH_spec A henv hk hin hci hc hN hvf hpins hrun

theorem strGateBeforeH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK) {V : EnvV} {env : Env}
    {pins : List NatOpPinSet} {pst pst' : Pins.PinSt} {inl : Handle × Handle} {s s' : C.CS} {x : DeclH}
    {d : Declaration} (henv : EnvWF env) (hk : KOK s V env) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hd : (C.store s).decD x = some d) (hpins : PinsNoStr pins)
    (hrun : strGateBeforeH C pins pst inl V x s = .ok (pst', s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      (declStoresString d = true → checkStrCertPin (pureOps .verified) pins env = .ok ()) := by
  unfold strGateBeforeH at hrun
  rw [hd] at hrun
  dsimp only at hrun
  cases hs : declStoresString d
  · rw [hs, ite_bool_false] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    exact ⟨hk, Ext.refl _, fun h => nomatch h⟩
  · rw [hs, ite_bool_true] at hrun
    obtain ⟨hk', hx, hr⟩ := strCertPinH_link A henv hk hin hpins hrun
    exact ⟨hk', hx, fun _ => hr⟩

/-! ## The gates over the core's invariant at a fixed prefix -/

/-- `strCertPinH_link` over the core's invariant `KOKP P P V s`. -/
theorem strCertPinH_pa {C : CoreI} {KOKP : Env → Env → EnvV → C.CS → Prop} {P : Env}
    (A : ArmEnv C (KOKd KOKP P)) {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
    {inl : Handle × Handle} (hP : EnvWF P) (hk : KOKP P P V s) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hpins : PinsNoStr pins) (hrun : strCertPinH C pins pst inl V s = .ok (pst', s')) :
    KOKP P P V s' ∧ (C.store s).Ext (C.store s') ∧ checkStrCertPin (pureOps .verified) pins P = .ok () := by
  obtain ⟨hk', hx, hr⟩ := strCertPinH_link A (env := P) hP ⟨hk, hP⟩ hin hpins hrun
  exact ⟨hk'.1, hx, hr⟩

theorem ofListGateH_pa {C : CoreI} {KOKP : Env → Env → EnvV → C.CS → Prop} {P : Env}
    (A : ArmEnv C (KOKd KOKP P)) {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
    {inl : Handle × Handle} {c : CInfoH} {v : ConstantVal} {e : Expr} {hint : ReducibilityHint}
    (hP : EnvWF P) (hk : KOKP P P V s) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hci : (C.store s).decCI c = some (.defnInfo v e hint))
    (hn : ofListGateNames.contains v.name = true) (hf : e.hasFvar = false)
    (hvr : resolves P e = true) (hpins : PinsNoStr pins)
    (hrun : ofListGateH C pins pst inl V c c.cv.name s = .ok (pst', s')) :
    KOKP P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkOfListGate (pureOps .verified) pins P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok () := by
  obtain ⟨hk', hx, hr⟩ := ofListGateH_link A (env := P) hP ⟨hk, hP⟩ hin hci (decCI_name hci)
    (List.contains_iff_mem.mp hn) hf hvr hpins hrun
  exact ⟨hk'.1, hx, hr⟩

/-- `strGateBeforeH_link` over the core's invariant `KOKP P P V s`. -/
theorem strGateBeforeH_pa {C : CoreI} {KOKP : Env → Env → EnvV → C.CS → Prop} {P : Env}
    (A : ArmEnv C (KOKd KOKP P)) {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
    {inl : Handle × Handle} {x : DeclH} {d : Declaration}
    (hP : EnvWF P) (hk : KOKP P P V s) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hd : (C.store s).decD x = some d) (hpins : PinsNoStr pins)
    (hrun : strGateBeforeH C pins pst inl V x s = .ok (pst', s')) :
    KOKP P P V s' ∧ (C.store s).Ext (C.store s') ∧
      (declStoresString d = true → checkStrCertPin (pureOps .verified) pins P = .ok ()) := by
  obtain ⟨hk', hx, hr⟩ := strGateBeforeH_link A (env := P) hP ⟨hk, hP⟩ hin hd hpins hrun
  exact ⟨hk'.1, hx, hr⟩

end ConLecheX86.Link
