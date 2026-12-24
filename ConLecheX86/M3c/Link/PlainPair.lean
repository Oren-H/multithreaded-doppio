-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.CtorTele
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.Knot
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Verify.PropWhen
import ConLeche.Verify.Level

public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLecheX86.Model

/-- **A full constructor of a plain family**: the head is a stored constructor at as many levels as it has level names, applied to all its parameters and
fields; its family is stored as never a proposition and without the structure law. -/
@[expose] def PlainCtor (env : Env) (e : Expr) : Prop :=
  ∃ c us cv nP nF T cvT caps, e.getAppFn = .const c us ∧ env.find? c = some (.ctorInfo cv nP nF T) ∧ e.getAppArgs.length = nP + nF ∧
    us.length = cv.levelParams.length ∧ env.find? T = some (.indInfo cvT caps) ∧ caps.neverZero = true ∧ caps.eta = false

/-! ## A type with `n` arrows as written -/

/-- `n` arrows as written, and `Q` of what stands behind them. -/
private def TeleEnd : Nat → (Expr → Prop) → Expr → Prop
  | 0, Q, e => Q e
  | n + 1, Q, .forallE _ b => TeleEnd n Q b
  | _ + 1, _, _ => False

private theorem teleEnd_of_stripPis {Q : Expr → Prop} : ∀ {n : Nat} {e b : Expr} {bs : List Expr}, e.stripPis n = some (bs, b) → Q b → TeleEnd n Q e
  | 0, e, b, bs, h, hq => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hq
  | n + 1, .forallE ty bo, b, bs, h, hq => by
    simp only [Expr.stripPis, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨bs', b', h, -, rfl⟩ := h
    exact teleEnd_of_stripPis (n := n) h hq
  | n + 1, .bvar _, _, _, h, _ | n + 1, .fvar _ _, _, _, h, _ | n + 1, .sort _, _, _, h, _ | n + 1, .const _ _, _, _, h, _ | n + 1, .app _ _, _, _, h, _
  | n + 1, .lam _ _, _, _, h, _ | n + 1, .letE _ _ _, _, _, h, _ | n + 1, .lit _, _, _, h, _ | n + 1, .proj _ _ _, _, _, h, _ => by
    simp [Expr.stripPis] at h

private theorem TeleEnd.inst {Q : Expr → Prop} (hQ : ∀ e v k, Q e → Q (e.instantiate1 v k)) :
    ∀ {n : Nat} {e : Expr} (v : Expr) (k : Nat), TeleEnd n Q e → TeleEnd n Q (e.instantiate1 v k)
  | 0, e, v, k, h => hQ e v k h
  | n + 1, .forallE ty bo, v, k, h => by
    simp only [Expr.instantiate1]
    exact TeleEnd.inst hQ (n := n) v (k + 1) h
  | n + 1, .bvar _, _, _, h | n + 1, .fvar _ _, _, _, h | n + 1, .sort _, _, _, h | n + 1, .const _ _, _, _, h | n + 1, .app _ _, _, _, h
  | n + 1, .lam _ _, _, _, h | n + 1, .letE _ _ _, _, _, h | n + 1, .lit _, _, _, h | n + 1, .proj _ _ _, _, _, h => absurd h (by simp [TeleEnd])

private theorem TeleEnd.arrow {Q : Expr → Prop} {n : Nat} {e : Expr} (h : TeleEnd (n + 1) Q e) : ∃ ty b, e = .forallE ty b ∧ TeleEnd n Q b := by
  cases e with
  | forallE ty b => exact ⟨ty, b, rfl, h⟩
  | _ => exact absurd h (by simp [TeleEnd])

/-- The family at `L` levels and with `m` arguments. -/
private def FamApp (T : Name) (L m : Nat) (e : Expr) : Prop := ∃ us, e.getAppFn = .const T us ∧ us.length = L ∧ e.getAppArgs.length = m

/-- A sort that is never zero. -/
private def PosSort (e : Expr) : Prop := ∃ s, e = .sort s ∧ Level.isEquiv s .zero = false

private theorem constHead_inst {T : Name} {us : List Level} (v : Expr) (k : Nat) : ∀ {e : Expr}, e.getAppFn = .const T us →
    (e.instantiate1 v k).getAppFn = .const T us ∧ (e.instantiate1 v k).getAppArgs.length = e.getAppArgs.length := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h
    obtain ⟨h1, h2⟩ := ihf h
    simp only [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs, List.length_append, List.length_cons, List.length_nil]
    exact ⟨h1, by rw [h2]⟩
  | const n ls => intro h; simpa [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs] using h
  | _ => intro h; simp [Expr.getAppFn] at h

private theorem FamApp.inst {T : Name} {L m : Nat} (e v : Expr) (k : Nat) (h : FamApp T L m e) : FamApp T L m (e.instantiate1 v k) := by
  obtain ⟨us, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := constHead_inst v k h1
  exact ⟨us, h4, h2, h5.trans h3⟩

private theorem PosSort.inst (e v : Expr) (k : Nat) (h : PosSort e) : PosSort (e.instantiate1 v k) := by
  obtain ⟨s, rfl, h⟩ := h
  exact ⟨s, by simp [Expr.instantiate1], h⟩

/-! ## con-leche's questions on terms that are read off -/

variable {eager : Bool} {env : Env}

private theorem ok_bind {α β : Type} (a : α) (g : α → Except CheckError β) : ((Except.ok a : Except CheckError α) >>= g) = g a := rfl

/-- The io type of a spine whose head's type has the arrows it needs. -/
private theorem inferIO_spine {Q : Expr → Prop} (hQ : ∀ e v k, Q e → Q (e.instantiate1 v k)) (d : Nat) {t₀ : Expr} :
    ∀ {e : Expr} {n : Nat}, inferTypeIO .verified eager env d e.getAppFn = .ok t₀ → TeleEnd (e.getAppArgs.length + n) Q t₀ →
      ∃ t, inferTypeIO .verified eager env d e = .ok t ∧ TeleEnd n Q t := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro n h0 ht
    obtain ⟨tf, h1, h2⟩ := ihf (n := n + 1) h0 (by
      have e1 : f.getAppArgs.length + (n + 1) = (Expr.app f a).getAppArgs.length + n := by
        simp only [Expr.getAppArgs, List.length_append, List.length_cons, List.length_nil]; omega
      rw [e1]; exact ht)
    obtain ⟨ty, b, rfl, h3⟩ := h2.arrow
    refine ⟨b.instantiate1 a, ?_, h3.inst hQ a 0⟩
    rw [inferTypeIO_unfold]
    show (inferTypeIO .verified eager env d f >>= fun tf => whnf .verified eager env d tf >>= _) = _
    rw [h1, ok_bind, whnf_forallE, ok_bind]
    rfl
  | _ =>
    intro n h0 ht
    exact ⟨t₀, h0, by simpa [Expr.getAppArgs] using ht⟩

/-- The io type of a constant at the right number of levels. -/
private theorem inferIO_const (d : Nat) {c : Name} {us : List Level} {ci : ConstantInfo} (hf : env.find? c = some ci)
    (hl : us.length = ci.toConstantVal.levelParams.length) : inferTypeIO .verified eager env d (.const c us) =
      .ok (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  rw [inferTypeIO_unfold]
  simp only [inferBodyIO, hf, hl, ↓reduceIte]
  rfl

/-- The core head form of a spine at a stored family is itself. -/
private theorem whnfCore_fam {T : Name} {cvT : ConstantVal} {caps : IndCaps} (hT : env.find? T = some (.indInfo cvT caps)) (c : Bool) (d : Nat)
    {us : List Level} : ∀ {e : Expr}, e.getAppFn = .const T us → whnfCore .verified eager env d e c = .ok e := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h
    have hf : f.getAppFn = .const T us := h
    have hi : iotaRec .verified (pureFns .verified eager env) env d (.app f a) = .ok none := by
      unfold iotaRec
      rw [h]
      simp only [hT]
      rfl
    rw [whnfCore_unfold]
    show (whnfCore .verified eager env d f c >>= _) = _
    rw [ihf hf, ok_bind]
    cases f with
    | lam t b => simp [Expr.getAppFn] at hf
    | _ => simp only [hi, ok_bind]; rfl
  | const n ls => intro _; rw [whnfCore_unfold]; rfl
  | _ => intro h; simp [Expr.getAppFn] at h

/-- No operation on literals bears the family's name. -/
private theorem reduceNat_fam (r : CoreFns) {T : Name} (hop : natOpName T = false) (hs : T ≠ natSuccName) (d : Nat) {us : List Level} {e : Expr}
    (h : e.getAppFn = .const T us) : reduceNat r env d e = .ok none := by
  simp only [natOpName, natOpNames, natDivModNames, byteOpNames, Bool.or_eq_false_iff, List.contains_cons, List.contains_nil, Bool.or_false,
    beq_eq_false_iff_ne, ne_eq] at hop
  unfold reduceNat
  split
  · simp only [Expr.getAppFn, Expr.const.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [ite_eq_right (fun hc => hs hc.1), ite_eq_right (by simp_all)]
    rfl
  · simp only [Expr.getAppFn, Expr.const.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [ite_eq_right (by simp_all), ite_eq_right (by simp_all)]
    rfl
  · rfl

/-- **The head form of a spine at a stored family is itself.** -/
private theorem whnf_fam {T : Name} {cvT : ConstantVal} {caps : IndCaps} (hT : env.find? T = some (.indInfo cvT caps)) (hop : natOpName T = false)
    (hs : T ≠ natSuccName) (d : Nat) {us : List Level} {e : Expr} (h : e.getAppFn = .const T us) : whnf .verified eager env d e = .ok e := by
  obtain ⟨k, hk⟩ := whnfLoopFuel_succ
  have hu : unfoldDefinition env e = none := by unfold unfoldDefinition; rw [h]; simp only [hT]
  rw [whnf_unfold]
  show whnfLoop (pureFns .verified eager env) env d whnfLoopFuel _ = _
  rw [hk]
  show whnfStep (pureFns .verified eager env) env d _ e = _
  unfold whnfStep
  rw [whnfCore_def, whnfCore_fam hT false d h, ok_bind, reduceNat_fam _ hop hs d h, ok_bind]
  simp only [hu]
  rfl

/-- A family that is never a proposition is not `Nat.succ`: that name's type is an arrow. -/
private theorem fam_ne_succ (henv : EnvWF env) {T : Name} {cvT : ConstantVal} {caps : IndCaps} (hT : env.find? T = some (.indInfo cvT caps))
    (hz : (formerZ cvT).isNever = true) : T ≠ natSuccName := by
  rintro rfl
  have hm := Env.find?_mem hT
  have hn : (ConstantInfo.indInfo cvT caps).name = natSuccName := by
    have := List.find?_some hT; simpa using this
  have hs := henv.shapes _ hm
  unfold litShapeOk at hs
  rw [ite_eq_right (by rw [hn]; decide), ite_eq_right (by rw [hn]; decide), ite_eq_left hn] at hs
  simp only [natSuccOk, Bool.and_eq_true] at hs
  obtain ⟨-, hs⟩ := hs
  split at hs
  · next c1 c2 heq =>
    have h1 : cvT.type = .forallE (.const c1 []) (.const c2 []) := heq
    unfold formerZ formerResSort at hz
    rw [h1] at hz
    simp [Expr.piResult, PropWhen.isNever] at hz
  · exact nomatch hs

/-- The result of a telescope is what stands behind its arrows, when no arrow stands there. -/
private theorem piResult_of_stripPis {s : Level} : ∀ {n : Nat} {e : Expr} {bs : List Expr}, e.stripPis n = some (bs, .sort s) → e.piResult = .sort s
  | 0, e, bs, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl
  | n + 1, .forallE ty bo, bs, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨bs', b', h, -, rfl⟩ := h
    exact piResult_of_stripPis (n := n) (e := bo) h
  | n + 1, .bvar _, _, h | n + 1, .fvar _ _, _, h | n + 1, .sort _, _, h | n + 1, .const _ _, _, h | n + 1, .app _ _, _, h
  | n + 1, .lam _ _, _, h | n + 1, .letE _ _ _, _, h | n + 1, .lit _, _, h | n + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

/-- A sort that is never zero is not zero at any levels. -/
private theorem posSort_subst {s : Level} (ks : List Name) (vs : List Level) (hz : (Level.zeronessOf s).isNever = true) :
    Level.isEquiv (Level.subst ks vs s) .zero = false := by
  cases he : Level.isEquiv (Level.subst ks vs s) .zero with
  | false => rfl
  | true =>
    have h1 := PropWhen.zeronessOf_sound (fun _ => 0) (Level.subst ks vs s)
    rw [Level.isEquiv_sound he, Level.zeronessOf_subst, PropWhen.isNever_iff.mp hz] at h1
    exact absurd h1 (by simp [Level.substPW, Level.eval, PropWhen.holds, PropWhen.bindZ])

/-- **What con-leche reads of a plain side**: its io type is the family applied and is its own head form; the io type of that is a sort that is not zero. -/
private theorem PlainCtor.types (henv : EnvWF env) (ht : CtorTele env) {e : Expr} (h : PlainCtor env e) (eager : Bool) (d : Nat) :
    ∃ T cvT caps us t s, env.find? T = some (.indInfo cvT caps) ∧ caps.eta = false ∧ t.getAppFn = .const T us ∧
      inferTypeIO .verified eager env d e = .ok t ∧ whnf .verified eager env d t = .ok t ∧
      inferTypeIO .verified eager env d t = .ok (.sort s) ∧ Level.isEquiv s .zero = false := by
  obtain ⟨c, us, cv, nP, nF, T, cvT, caps, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨hop, cvT', caps', bs, body, ls, g1, g2, g3, g4, g5⟩ : CtorTeleAt env cv (nP + nF) T := by
    rcases ht c cv nP nF T h2 with h | ⟨ci, h8, h9⟩
    · exact h
    · rw [h5] at h8
      exact absurd (h9 cvT caps (Option.some.inj h8).symm) (by rw [h6]; decide)
  rw [h5] at g1
  cases g1
  obtain ⟨bs', s, g5⟩ := g5 h6
  have hz : (formerZ cvT).isNever = true := henv.inds _ (Env.find?_mem h5) cvT caps rfl h6
  have t1 : TeleEnd (e.getAppArgs.length + 0) (FamApp T cvT.levelParams.length body.getAppArgs.length)
      (cv.type.instantiateLevelParams cv.levelParams us) := by
    rw [Nat.add_zero, h3]
    refine teleEnd_of_stripPis (by rw [Expr.stripPis_instantiateLevelParams, g2]; rfl) ⟨ls.map (Level.subst cv.levelParams us), ?_, ?_, ?_⟩
    · rw [Expr.getAppFn_instantiateLevelParams, g3]; simp [Expr.instantiateLevelParams]
    · rw [List.length_map, g4]
    · rw [Expr.getAppArgs_instantiateLevelParams, List.length_map]
  obtain ⟨t, i1, us', i2, i3, i4⟩ := inferIO_spine (eager := eager) FamApp.inst d (e := e) (n := 0)
    (by rw [h1]; exact inferIO_const d h2 h4) t1
  have t2 : TeleEnd (t.getAppArgs.length + 0) PosSort (cvT.type.instantiateLevelParams cvT.levelParams us') := by
    rw [Nat.add_zero, i4]
    refine teleEnd_of_stripPis (by rw [Expr.stripPis_instantiateLevelParams, g5]; rfl)
      ⟨Level.subst cvT.levelParams us' s, rfl, ?_⟩
    exact posSort_subst _ us' (by
      unfold formerZ formerResSort at hz
      rw [piResult_of_stripPis g5] at hz
      exact hz)
  obtain ⟨t', j1, s', rfl, j2⟩ := inferIO_spine (eager := eager) PosSort.inst d (e := t) (n := 0)
    (by rw [i2]; exact inferIO_const d h5 i3) t2
  exact ⟨T, cvT, caps, us', t, s', h5, h7, i2, i1, whnf_fam h5 hop (fam_ne_succ henv h5 hz) d i2, j1, j2⟩

/-! ## The law -/

private theorem PlainCtor.noRecEta (r : CoreFns) {a b : Expr} (h : PlainCtor env b) (d : Nat) : recEtaCert .verified r env d a b = .ok false := by
  obtain ⟨c, us, cv, nP, nF, T, cvT, caps, h1, h2, -⟩ := h
  have hp : recEtaPartial env b = none := by unfold recEtaPartial; rw [h1]; simp only [h2]
  unfold recEtaCert
  rw [hp]
  split <;> rfl

private theorem PlainCtor.noStructEta (henv : EnvWF env) (ht : CtorTele env) {a b : Expr} (ha : PlainCtor env a) (hb : PlainCtor env b) (eager : Bool)
    (d : Nat) : structEtaCert (pureFns .verified eager env) env d a b = .ok false := by
  obtain ⟨T, cvT, caps, us, t, s, g1, g2, g3, g4, g5, -⟩ := hb.types henv ht eager d
  have hs : etaCtorShape env a = true := by
    obtain ⟨c, us, cv, nP, nF, T, cvT, caps, h1, h2, h3, -⟩ := ha
    unfold etaCtorShape; rw [h1]; simp only [h2, h3, BEq.rfl]
  unfold structEtaCert structEtaFull
  simp only [hs, ↓reduceIte]
  rw [inferTypeIO_def, g4, ok_bind, whnf_def, g5, ok_bind]
  unfold structEtaCertWith
  rw [g3]
  simp only [g1, g2, Bool.false_eq_true, false_and, ↓reduceIte]
  (repeat' split) <;> rfl

private theorem PlainCtor.noUnit (henv : EnvWF env) (ht : CtorTele env) {a : Expr} (b : Expr) (ha : PlainCtor env a) (eager : Bool) (d : Nat) :
    structUnitCert (pureFns .verified eager env) env d a b = .ok false := by
  obtain ⟨T, cvT, caps, us, t, s, g1, g2, g3, g4, g5, -⟩ := ha.types henv ht eager d
  have hf : t.isForallE = false := by cases t <;> first | rfl | simp [Expr.getAppFn] at g3
  have hu : unitLikeLoop (pureFns .verified eager env) env unitLikeFuel d t = .ok false := by
    have hn : unitLikeShape env t = none := by unfold unitLikeShape; rw [g3]; simp only [g1, g2, Bool.false_eq_true, false_and, ↓reduceIte]
    obtain ⟨n, hn'⟩ : ∃ n, unitLikeFuel = n + 1 := ⟨4611686018427387903, by unfold unitLikeFuel; rfl⟩
    rw [hn']
    unfold unitLikeLoop
    rw [whnf_def, g5, ok_bind]
    unfold unitLikeStruct
    rw [hn]
    cases t <;> first | rfl | simp [Expr.isForallE] at hf
  unfold structUnitCert
  rw [inferTypeIO_def, g4, ok_bind, whnf_def, g5, ok_bind, hf, hu]
  rfl

private theorem PlainCtor.noProof (henv : EnvWF env) (ht : CtorTele env) {a b : Expr} (ha : PlainCtor env a) (hb : PlainCtor env b) (eager : Bool)
    (d : Nat) : proofIrrel (pureFns .verified eager env) d a b = .ok false := by
  obtain ⟨-, -, -, -, t, s, -, -, -, g1, -, g2, g3⟩ := ha.types henv ht eager d
  obtain ⟨-, -, -, -, t', s', -, -, -, h1, -, h2, h3⟩ := hb.types henv ht eager d
  unfold proofIrrel
  simp only [inferTypeIO_def, whnf_def, g1, g2, h1, h2, ok_bind, whnf_sort, g3, h3]
  rfl

/-- **THE LAW: two plain sides are no pair for the fallback comparison.** con-leche's six questions end, and each is answered no. -/
theorem stuckIrrel_plain (henv : EnvWF env) (ht : CtorTele env) {a b : Expr} (ha : PlainCtor env a) (hb : PlainCtor env b) (eager : Bool) (d : Nat) :
    stuckIrrel .verified (pureFns .verified eager env) env d a b = .ok false := by
  unfold stuckIrrel
  rw [hb.noRecEta, ok_bind, ha.noRecEta, ok_bind, ha.noStructEta henv ht hb, ok_bind, hb.noStructEta henv ht ha, ok_bind, ha.noUnit henv ht b, ok_bind]
  exact ha.noProof henv ht hb eager d

end ConLecheX86.Link.M3c
