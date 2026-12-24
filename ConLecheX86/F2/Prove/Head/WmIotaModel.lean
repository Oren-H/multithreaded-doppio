-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Red
open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.WmIota

export ConLecheX86.Link.Head (HeadK headK numA nodeLs shortOK rkKey rkPlace rkRule rkShort rkSet rkPut rkKeep)

/-- What `wm_iota` answers. -/
abbrev WmI := ConLecheX86.Link.Head.IotaAns

/-- No certificate is needed, read off the environment's table alone. -/
abbrev noCertNear (fe : EnvV) (isK : Bool) (induct : Handle) (n : Nat) : RM Bool := ConLecheX86.Link.Head.noCertNearH fe isK induct n

/-- **`wm_iota`'s model**, at the recursor's node `r`. -/
noncomputable abbrev wmIotaHF2 (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool)
    (rules : List RecRuleH) (m : Handle) : RM WmI := ConLecheX86.Link.Head.wmIotaHF2 fe eager k d c r cv mI isK rules m

/-- The rule for a major made ready. -/
noncomputable abbrev ruleStep (fe : EnvV) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (v : MajorViewH) : RM WmI := ConLecheX86.Link.Head.ruleStepHF2 fe c r isK rules v

/-- The short way: the head normal form of the major. -/
noncomputable abbrev shortWay (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM WmI :=
  ConLecheX86.Link.Head.shortHF2 fe eager k d c r isK rules m

/-- The major made ready by `prepareMajorHF2`. -/
noncomputable abbrev slowWay (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM WmI :=
  ConLecheX86.Link.Head.slowHF2 fe eager k d c r isK rules m

/-- A major that is no constructor's application as it stands. -/
noncomputable abbrev prepWay (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM WmI :=
  ConLecheX86.Link.Head.prepHF2 fe eager k d c r cv mI isK rules m

/-- Behind the binders: the tests before the short way, and what is kept when they pass. -/
noncomputable def tests (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) : RM WmI := do
  let σ ← get
  if shortOK fe σ.store isK rules = true then do
    rkPut (rkKey r 0) (RkSlot.short r)
    shortWay fe eager k d c r isK rules m
  else slowWay fe eager k d c r isK rules m

/-- The short way behind the head normal form and the literal. -/
noncomputable def shortTail (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m₁ : Handle) : RM WmI := do
  let σ ← get
  match headK fe σ.store m₁ with
  | .ctor cj usj cvj nP nF ind =>
    match rkRule σ r cj (numA σ.store m₁) with
    | some (b, nf) => pure (.fire b m₁ nf)
    | none => ruleStep fe c r isK rules (.ctor m₁ cj usj cvj nP nF ind)
  | .far => do ruleStep fe c r isK rules (← majorToCtorHF2 fe eager k d c isK rules m₁)
  | .other => pure .no

/-- What the kept rule's write leaves. -/
def keepS (fe : EnvV) (r cj b : Handle) (nf na : Nat) (σ : RState) : RState :=
  if (fe.base.findH σ.store cj).isSome ∧ na ≤ 65535 then rkSet σ (rkKey r cj) (.rule r cj b nf na) else σ

section Runs

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c r : Handle} {cv : CValH} {mI : Nat} {isK : Bool} {rules : List RecRuleH} {m m₀ m₁ : Handle}
  {σ σ₁ σ₂ : RState} {cj usj b ind : Handle} {cvj : CValH} {nP nF nf : Nat} {rl : RecRuleH} {L : List Handle}

theorem ite_run {α : Type} {p : Prop} [Decidable p] (x y : RM α) (σ : RState) : (if p then x else y) σ = if p then x σ else y σ := by split <;> rfl

theorem rkKeep_run (na : Nat) : rkKeep fe r cj b nf na σ = .ok ((), keepS fe r cj b nf na σ) := by
  unfold ConLecheX86.Link.Head.rkKeep keepS
  rw [RM.bind_ok get_run, ite_run]
  split <;> rfl

/-! ## The rule for a major made ready -/

theorem rs_stuck {e : Handle} : ruleStep fe c r isK rules (.stuck e) σ = .ok (.no, σ) := rfl

theorem rs_norule (hf : rules.find? (fun r' => r'.ctor == cj) = none) : ruleStep fe c r isK rules (.ctor m cj usj cvj nP nF ind) σ = .ok (.no, σ) := by
  unfold ruleStep ConLecheX86.Link.Head.ruleStepHF2
  simp only [hf]
  rfl

theorem rs_km (hf : rules.find? (fun r' => r'.ctor == cj) = some rl) (ha : Red.appArgsAccS σ.store m [] = some L) (hsz : L.length ≠ nP + rl.nfields) :
    ruleStep fe c r isK rules (.ctor m cj usj cvj nP nF ind) σ = .ok (.no, σ) := by
  unfold ruleStep ConLecheX86.Link.Head.ruleStepHF2
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_false]
  rfl

theorem rs_ask (hf : rules.find? (fun r' => r'.ctor == cj) = some rl) (ha : Red.appArgsAccS σ.store m [] = some L) (hsz : L.length = nP + rl.nfields)
    (hn : noCertNear fe isK ind (recFireLevelCountH rl cvj.lps) σ = .ok (false, σ)) :
    ruleStep fe c r isK rules (.ctor m cj usj cvj nP nF ind) σ = .ok (.ask, σ) := by
  unfold ruleStep ConLecheX86.Link.Head.ruleStepHF2
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_true]
  rw [RM.bind_ok hn]
  rfl

theorem rs_fire (hf : rules.find? (fun r' => r'.ctor == cj) = some rl) (ha : Red.appArgsAccS σ.store m [] = some L) (hsz : L.length = nP + rl.nfields)
    (hn : noCertNear fe isK ind (recFireLevelCountH rl cvj.lps) σ = .ok (true, σ))
    (hb : ruleBodyAtH fe (ruleBodyComputeF2 fe) (c, cj, nodeLs σ.store r) σ = .ok (b, σ₂)) :
    ruleStep fe c r isK rules (.ctor m cj usj cvj nP nF ind) σ = .ok (.fire b m rl.nfields, keepS fe r cj b rl.nfields (nP + rl.nfields) σ₂) := by
  unfold ruleStep ConLecheX86.Link.Head.ruleStepHF2
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_true]
  rw [RM.bind_ok hn]
  simp only [ite_true]
  rw [RM.bind_ok get_run, RM.bind_ok hb, RM.bind_ok (rkKeep_run _)]
  rfl

/-! ## The short way -/

theorem sh_run (hw : k.whnf d m σ = .ok (m₀, σ₁)) (hl : litToCtorIfNatHF2 fe eager m₀ σ₁ = .ok (m₁, σ₂)) :
    shortWay fe eager k d c r isK rules m σ = shortTail fe eager k d c r isK rules m₁ σ₂ := by
  unfold shortWay ConLecheX86.Link.Head.shortHF2 shortTail
  rw [RM.bind_ok hw, RM.bind_ok hl]
  rfl

theorem sh_other (h : headK fe σ.store m₁ = .other) : shortTail fe eager k d c r isK rules m₁ σ = .ok (.no, σ) := by
  unfold shortTail
  rw [RM.bind_ok get_run, h]
  rfl

theorem sh_far (h : headK fe σ.store m₁ = .far) :
    shortTail fe eager k d c r isK rules m₁ σ = (majorToCtorHF2 fe eager k d c isK rules m₁ >>= ruleStep fe c r isK rules) σ := by
  unfold shortTail
  rw [RM.bind_ok get_run, h]

theorem sh_hit (h : headK fe σ.store m₁ = .ctor cj usj cvj nP nF ind) (hq : rkRule σ r cj (numA σ.store m₁) = some (b, nf)) :
    shortTail fe eager k d c r isK rules m₁ σ = .ok (.fire b m₁ nf, σ) := by
  unfold shortTail
  rw [RM.bind_ok get_run, h]
  simp only [hq]
  rfl

theorem sh_miss (h : headK fe σ.store m₁ = .ctor cj usj cvj nP nF ind) (hq : rkRule σ r cj (numA σ.store m₁) = none) :
    shortTail fe eager k d c r isK rules m₁ σ = ruleStep fe c r isK rules (.ctor m₁ cj usj cvj nP nF ind) σ := by
  unfold shortTail
  rw [RM.bind_ok get_run, h]
  simp only [hq]

/-! ## Behind the binders -/

theorem pt_yes (h : shortOK fe σ.store isK rules = true) :
    tests fe eager k d c r isK rules m σ = shortWay fe eager k d c r isK rules m (rkSet σ (rkKey r 0) (RkSlot.short r)) := by
  unfold tests
  rw [RM.bind_ok get_run, ite_eq_left h]
  rfl

theorem pt_no (h : shortOK fe σ.store isK rules = false) : tests fe eager k d c r isK rules m σ = slowWay fe eager k d c r isK rules m σ := by
  unfold tests
  rw [RM.bind_ok get_run, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

theorem slow_run {v : MajorViewH} (h : prepareMajorHF2 fe eager k d c isK rules m σ = .ok (v, σ₁)) :
    slowWay fe eager k d c r isK rules m σ = ruleStep fe c r isK rules v σ₁ := by
  unfold slowWay ConLecheX86.Link.Head.slowHF2
  rw [RM.bind_ok h]

/-- What is left behind the binders' count, where `rest` is what follows it: nothing when the type has too few. -/
noncomputable def peeled (cv : CValH) (mI : Nat) (rest : RM WmI) (σ : RState) : Except Stop (WmI × RState) :=
  if (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true then rest σ else .ok (.no, σ)

theorem prep_hit (h : rkShort σ r = true) : prepWay fe eager k d c r cv mI isK rules m σ = shortWay fe eager k d c r isK rules m σ := by
  unfold prepWay ConLecheX86.Link.Head.prepHF2
  rw [RM.bind_ok get_run, ite_eq_left h]

theorem prep_miss (h : rkShort σ r = false) : prepWay fe eager k d c r cv mI isK rules m σ = peeled cv mI (tests fe eager k d c r isK rules m) σ := by
  unfold prepWay ConLecheX86.Link.Head.prepHF2 peeled
  rw [RM.bind_ok get_run, ite_eq_right (by rw [h]; exact Bool.false_ne_true), ite_run]
  split
  · rename_i hp
    unfold tests
    rw [RM.bind_ok get_run]
  · rfl

/-! ## The raw major -/

/-- The raw major is `Nat.succ` of one argument. -/
def Succ1 (fe : EnvV) (cj : Handle) (n : Nat) : Prop := M3c.wkIs fe cj .natSuccName = true ∧ n = 1

theorem wi_other (h : headK fe σ.store m = .other) : wmIotaHF2 fe eager k d c r cv mI isK rules m σ = prepWay fe eager k d c r cv mI isK rules m σ := by
  unfold wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [h]

theorem wi_far (h : headK fe σ.store m = .far) : wmIotaHF2 fe eager k d c r cv mI isK rules m σ = peeled cv mI (slowWay fe eager k d c r isK rules m) σ := by
  unfold wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2 peeled
  rw [RM.bind_ok get_run]
  simp only [h]
  rw [ite_run]; rfl

theorem wi_succ0 (h : headK fe σ.store m = .ctor cj usj cvj nP nF ind) (hs : Succ1 fe cj (numA σ.store m)) (hl : σ.store.lsLen? usj = some 0) :
    wmIotaHF2 fe eager k d c r cv mI isK rules m σ = prepWay fe eager k d c r cv mI isK rules m σ := by
  unfold wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [h]
  rw [ite_eq_left (show (M3c.wkIs fe cj .natSuccName = true ∧ numA σ.store m = 1) from hs), ite_eq_left hl]

theorem wi_succL (h : headK fe σ.store m = .ctor cj usj cvj nP nF ind) (hs : Succ1 fe cj (numA σ.store m)) (hl : σ.store.lsLen? usj ≠ some 0) :
    wmIotaHF2 fe eager k d c r cv mI isK rules m σ = peeled cv mI (slowWay fe eager k d c r isK rules m) σ := by
  unfold wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2 peeled
  rw [RM.bind_ok get_run]
  simp only [h]
  rw [ite_eq_left (show (M3c.wkIs fe cj .natSuccName = true ∧ numA σ.store m = 1) from hs), ite_eq_right hl, ite_run]; rfl

theorem wi_hit (h : headK fe σ.store m = .ctor cj usj cvj nP nF ind) (hs : ¬ Succ1 fe cj (numA σ.store m)) (hq : rkRule σ r cj (numA σ.store m) = some (b, nf)) :
    wmIotaHF2 fe eager k d c r cv mI isK rules m σ = .ok (.fire b m nf, σ) := by
  unfold wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [h]
  rw [ite_eq_right (show ¬ (M3c.wkIs fe cj .natSuccName = true ∧ numA σ.store m = 1) from hs)]
  simp only [hq]
  rfl

theorem wi_miss (h : headK fe σ.store m = .ctor cj usj cvj nP nF ind) (hs : ¬ Succ1 fe cj (numA σ.store m)) (hq : rkRule σ r cj (numA σ.store m) = none) :
    wmIotaHF2 fe eager k d c r cv mI isK rules m σ = peeled cv mI (ruleStep fe c r isK rules (.ctor m cj usj cvj nP nF ind)) σ := by
  unfold wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2 peeled
  rw [RM.bind_ok get_run]
  simp only [h]
  rw [ite_eq_right (show ¬ (M3c.wkIs fe cj .natSuccName = true ∧ numA σ.store m = 1) from hs)]
  simp only [hq]
  rw [ite_run]; rfl

theorem peeled_yes {rest : RM WmI} (h : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true) : peeled cv mI rest σ = rest σ := by unfold peeled; rw [ite_eq_left h]

theorem peeled_no {rest : RM WmI} (h : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = false) : peeled cv mI rest σ = .ok (.no, σ) := by
  unfold peeled; rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-! ## What stands at the head -/

theorem hk_const {h : Handle} (hfn : Red.appFnS σ.store m = some h) (hv : σ.store.viewE? h = some (.const cj usj)) :
    headK fe σ.store m = match fe.base.findH σ.store cj with
      | some (.ctorInfo cvj nP nF ind) => .ctor cj usj cvj nP nF ind
      | some _ => .other
      | none => .far := by
  unfold ConLecheX86.Link.Head.headK
  rw [hfn]; dsimp only; rw [hv]; dsimp only
  cases fe.base.findH σ.store cj with
  | none => rfl
  | some v => cases v <;> rfl

theorem hk_other {h : Handle} {v : NodeE} (hfn : Red.appFnS σ.store m = some h) (hv : σ.store.viewE? h = some v) (hn : ∀ cj usj, v ≠ .const cj usj) :
    headK fe σ.store m = .other := by
  unfold ConLecheX86.Link.Head.headK
  rw [hfn]; dsimp only; rw [hv]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem numA_of {n : Nat} (h : Red.numArgsS σ.store m 0 = some n) : numA σ.store m = n := by unfold ConLecheX86.Link.Head.numA; rw [h]; rfl

end Runs

end ConLecheX86.F2.Prove.F7.WmIota
