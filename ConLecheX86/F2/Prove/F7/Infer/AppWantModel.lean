import ConLecheX86.F2.Prove.F7.Infer.AppModel
import ConLecheX86.Hand.Prove.F7.Infer.MissHit
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-! ## The test of the lambda's case -/

/-- The walk's test at an arrow: the plain tower, a lambda without a lasting kept type, a domain that is an arrow. -/
def caseH (on : Bool) (probe : Handle → RM (Option Handle)) (dom a : Handle) : RM Bool :=
  if on = true then lamArgH probe dom a else pure false

theorem caseH_not_lam {on : Bool} {probe : Handle → RM (Option Handle)} {dom a : Handle} {σ : RState} {v : NodeE}
    (ha : σ.store.viewE? a = some v) (hn : tagOf (.e v) ≠ 6) : caseH on probe dom a σ = .ok (false, σ) := by
  cases on
  · rfl
  · show lamArgH probe dom a σ = _
    unfold lamArgH
    rw [RM.bind_ok (viewE_ok.2 ⟨ha, rfl⟩)]
    cases v
    case lam => exact absurd rfl hn
    all_goals rfl

theorem caseH_kept {on : Bool} {probe : Handle → RM (Option Handle)} {dom a t b x : Handle} {σ : RState}
    (ha : σ.store.viewE? a = some (.lam t b)) (hp : probe a σ = .ok (some x, σ)) : caseH on probe dom a σ = .ok (false, σ) := by
  cases on
  · rfl
  · show lamArgH probe dom a σ = _
    unfold lamArgH
    rw [RM.bind_ok (viewE_ok.2 ⟨ha, rfl⟩)]
    simp only
    rw [RM.bind_ok hp]
    rfl

theorem caseH_not_pi {on : Bool} {probe : Handle → RM (Option Handle)} {dom a t b : Handle} {σ : RState} {v : NodeE}
    (ha : σ.store.viewE? a = some (.lam t b)) (hp : probe a σ = .ok (none, σ)) (hd : σ.store.viewE? dom = some v)
    (hn : tagOf (.e v) ≠ 7) : caseH on probe dom a σ = .ok (false, σ) := by
  cases on
  · rfl
  · show lamArgH probe dom a σ = _
    unfold lamArgH
    rw [RM.bind_ok (viewE_ok.2 ⟨ha, rfl⟩)]
    simp only
    rw [RM.bind_ok hp]
    simp only
    rw [RM.bind_ok (viewE_ok.2 ⟨hd, rfl⟩)]
    cases v
    case forallE => exact absurd rfl hn
    all_goals rfl

theorem caseH_yes {probe : Handle → RM (Option Handle)} {dom a t b x y : Handle} {σ : RState}
    (ha : σ.store.viewE? a = some (.lam t b)) (hp : probe a σ = .ok (none, σ)) (hd : σ.store.viewE? dom = some (.forallE x y)) :
    caseH true probe dom a σ = .ok (true, σ) := by
  show lamArgH probe dom a σ = _
  unfold lamArgH
  rw [RM.bind_ok (viewE_ok.2 ⟨ha, rfl⟩)]
  simp only
  rw [RM.bind_ok hp]
  simp only
  rw [RM.bind_ok (viewE_ok.2 ⟨hd, rfl⟩)]
  rfl

/-- The lasting probe reads the state. -/
theorem keptTypeH_ok (eager : Bool) (a : Handle) (σ : RState) :
    keptTypeH eager a σ = .ok (((σ.memos eager).get .infer).get? a, σ) := rfl

/-! ## The kept accepted types -/

theorem wantGetH_same {e : Bool} {fe : EnvV} {a : Handle} {o : Option Handle} {σ σ' : RState} (h : wantGetH e fe a σ = .ok (o, σ')) : σ = σ' := by
  cases h; rfl

/-- The type was accepted before. -/
theorem lamK_hit {e : Bool} {fe : EnvV} {b : Nat → Handle → Handle → RM (Handle × Bool)} {d : Nat} {P a : Handle} {σ : RState}
    (h : wantGetH e fe a σ = .ok (some P, σ)) : inferLamKH e fe b d P a σ = .ok ((P, true), σ) := by
  unfold inferLamKH
  rw [RM.bind_ok h, ite_eq_left rfl]
  rfl

/-- The body's answer is the lambda's own type. -/
theorem lamK_own {e : Bool} {fe : EnvV} {b : Nat → Handle → Handle → RM (Handle × Bool)} {d : Nat} {P a T : Handle} {o : Option Handle} {σ σ₁ : RState}
    (h : wantGetH e fe a σ = .ok (o, σ)) (hne : o ≠ some P) (hb : b d P a σ = .ok ((T, false), σ₁)) : inferLamKH e fe b d P a σ = .ok ((T, false), σ₁) := by
  unfold inferLamKH
  rw [RM.bind_ok h, ite_eq_right hne, RM.bind_ok hb]
  rfl

/-- The body's answer is the wanted type, accepted: it is kept. -/
theorem lamK_acc {e : Bool} {fe : EnvV} {b : Nat → Handle → Handle → RM (Handle × Bool)} {d : Nat} {P a T : Handle} {o : Option Handle} {σ σ₁ σ₂ : RState}
    (h : wantGetH e fe a σ = .ok (o, σ)) (hne : o ≠ some P) (hb : b d P a σ = .ok ((T, true), σ₁)) (hp : wantPutH e fe a P σ₁ = .ok ((), σ₂)) :
    inferLamKH e fe b d P a σ = .ok ((T, true), σ₂) := by
  unfold inferLamKH
  rw [RM.bind_ok h, ite_eq_right hne, RM.bind_ok hb]
  simp only [↓reduceIte]
  rw [RM.bind_ok hp]
  rfl

/-- A name of the wanted type is not installed: nothing is kept. -/
theorem wantPutH_no {e : Bool} {fe : EnvV} {a P : Handle} {σ : RState} (h : σ.store.resBit P = false) : wantPutH e fe a P σ = .ok ((), σ) := by
  show (if σ.store.resBit P = true then wantPut1H e fe a P else pure ()) σ = _
  rw [h]
  rfl

theorem wantPutH_yes {e : Bool} {fe : EnvV} {a P : Handle} {σ : RState} (h : σ.store.resBit P = true) : wantPutH e fe a P σ = wantPut1H e fe a P σ := by
  show (if σ.store.resBit P = true then wantPut1H e fe a P else pure ()) σ = _
  rw [ite_eq_left h]

/-! ## The spine walk, one step -/

section

variable (on : Bool) (probe : Handle → RM (Option Handle)) (put : Handle → Handle → RM Unit)
  (bodyW : Nat → Handle → Handle → RM (Handle × Bool)) (k : KnotH) (fe : EnvV) (d : Nat)

theorem spineW_nil (ty : Handle) (acc : Array Handle) (σ : RState) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc [] σ = instListRevHF2 ty acc 0 σ := by
  rw [inferSpineWHF2.eq_1]

/-- Not the lambda's case, and the domain MATCHES the argument's type. -/
theorem spineW_pi_hit {ty dom body a ta : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (false, σ))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hm : domMatchSl σ₁.store dom acc ta = true) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body (acc.push a) rest σ₁ := by
  rw [inferSpineWHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok (domMatchH_ok dom acc ta σ₁), hm]
  rfl

/-- Not the lambda's case, and the domain does NOT match. -/
theorem spineW_pi_miss {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (false, σ))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hm : domMatchSl σ₁.store dom acc ta = false)
    (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂)) (h3 : defeqArgH k fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body (acc.push a) rest σ₃ := by
  rw [inferSpineWHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok (domMatchH_ok dom acc ta σ₁), hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok h2, RM.bind_ok h3]
  rfl

/-- Not a `∀`, and its weak head normal form has no loose variable by its header. -/
theorem spineW_npi {ty a ty' w dom body ta : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ σ₄ : RState} (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7)
    (h1 : instListRevHF2 ty acc 0 σ = .ok (ty', σ₁)) (h2 : k.whnf d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) (h0 : σ₂.store.lbr w = 0) (h3 : k.infer d a σ₂ = .ok (ta, σ₃))
    (h4 : defeqArgH k fe d a ta dom σ₃ = .ok (true, σ₄)) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body #[a] rest σ₄ := by
  rw [inferSpineWHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  cases v
  case forallE => exact absurd rfl hnp
  all_goals
    simp only
    rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]
    simp only
    rw [RM.bind_ok (show noVarH w σ₂ = .ok (true, σ₂) from congrArg (fun b => Except.ok (b, σ₂)) (by rw [h0]; rfl))]
    simp only [↓reduceIte]
    rw [RM.bind_ok h3, RM.bind_ok h4]
    rfl

/-- The question of a header's range reads the state. -/
theorem noVarH_run (w : Handle) (σ : RState) : noVarH w σ = .ok (σ.store.lbr w == 0, σ) := rfl

/-! The walk without the short ways, one step. -/

theorem spineE_nil (ty : Handle) (acc : Array Handle) (σ : RState) : inferSpineEHF2 k fe d ty acc [] σ = instListRevHF2 ty acc 0 σ := by
  rw [inferSpineEHF2.eq_1]

/-- An arrow: the argument's type, the domain built, the comparison. -/
theorem spineE_pi {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle} {σ σ₁ σ₂ σ₃ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) (h1 : k.infer d a σ = .ok (ta, σ₁)) (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂))
    (h3 : defeqArgH k fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineEHF2 k fe d ty acc (a :: rest) σ = inferSpineEHF2 k fe d body (acc.push a) rest σ₃ := by
  rw [inferSpineEHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3]
  rfl

theorem spineE_npi {ty a ty' w dom body : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle} {σ σ₁ σ₂ : RState}
    (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7) (h1 : instListRevHF2 ty acc 0 σ = .ok (ty', σ₁)) (h2 : k.whnf d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) :
    inferSpineEHF2 k fe d ty acc (a :: rest) σ = inferSpineEHF2 k fe d w #[] (a :: rest) σ₂ := by
  rw [inferSpineEHF2.eq_2, inferSpineEHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩), RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]
  cases v
  case forallE => exact absurd rfl hnp
  all_goals
    simp only
    rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]
    rfl

/-- Not a `∀`, and the weak head normal form has a loose variable by its header: the walk without the short ways, at the same argument. -/
theorem spineW_npi_open {ty a ty' w dom body : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ : RState} (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7)
    (h1 : instListRevHF2 ty acc 0 σ = .ok (ty', σ₁)) (h2 : k.whnf d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) (h0 : σ₂.store.lbr w ≠ 0) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ = inferSpineEHF2 k fe d w #[] (a :: rest) σ₂ := by
  rw [inferSpineWHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  cases v
  case forallE => exact absurd rfl hnp
  all_goals
    simp only
    rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]
    simp only
    rw [RM.bind_ok (noVarH_run w σ₂), show (σ₂.store.lbr w == 0) = false by simpa using h0]
    rfl

/-- **The arguments behind the head's type**: the walk with the short ways. -/
theorem spineA_plain {e tf : Handle} {args : List Handle} {σ : RState} (hon : on = true) (he : σ.store.lbr e = 0) (ht : σ.store.lbr tf = 0) :
    inferSpineAHF2 on probe put bodyW k fe d e tf args σ = inferSpineWHF2 on probe put bodyW k fe d tf #[] args σ := by
  show (if (on && σ.store.lbr e == 0 && σ.store.lbr tf == 0) = true then inferSpineWHF2 on probe put bodyW k fe d tf #[] args else inferSpineEHF2 k fe d tf #[] args) σ = _
  rw [hon, he, ht]
  rfl

/-- The walk without them. -/
theorem spineA_open {e tf : Handle} {args : List Handle} {σ : RState} (h : ¬ (on = true ∧ σ.store.lbr e = 0 ∧ σ.store.lbr tf = 0)) :
    inferSpineAHF2 on probe put bodyW k fe d e tf args σ = inferSpineEHF2 k fe d tf #[] args σ := by
  show (if (on && σ.store.lbr e == 0 && σ.store.lbr tf == 0) = true then inferSpineWHF2 on probe put bodyW k fe d tf #[] args else inferSpineEHF2 k fe d tf #[] args) σ = _
  rw [ite_eq_right (by simpa [and_assoc] using h)]

/-- **The lambda's case, the answer is the domain, exact**: the type is kept, the next argument. -/
theorem spineW_lam_same {ty dom body a dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (true, σ))
    (h1 : instListRevHF2 dom acc 0 σ = .ok (dom', σ₁)) (h2 : bodyW d dom' a σ₁ = .ok ((dom', false), σ₂))
    (h3 : put a dom' σ₂ = .ok ((), σ₃)) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body (acc.push a) rest σ₃ := by
  rw [inferSpineWHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [RM.bind_ok h3]

/-- **The lambda's case, the answer is the domain, accepted**: nothing is kept, the next argument. -/
theorem spineW_lam_acc {ty dom body a dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (true, σ))
    (h1 : instListRevHF2 dom acc 0 σ = .ok (dom', σ₁)) (h2 : bodyW d dom' a σ₁ = .ok ((dom', true), σ₂)) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body (acc.push a) rest σ₂ := by
  rw [inferSpineWHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [↓reduceIte]

/-- **The lambda's case, the answer is another term** (the lambda's own type): it is kept, then the argument check. -/
theorem spineW_lam_other {ty dom body a dom' ta : Handle} {b : Bool} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ σ₄ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (true, σ))
    (h1 : instListRevHF2 dom acc 0 σ = .ok (dom', σ₁)) (h2 : bodyW d dom' a σ₁ = .ok ((ta, b), σ₂)) (hne : ta ≠ dom')
    (h3 : put a ta σ₂ = .ok ((), σ₃)) (h4 : defeqArgH k fe d a ta dom' σ₃ = .ok (true, σ₄)) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body (acc.push a) rest σ₄ := by
  rw [inferSpineWHF2.eq_2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [hne, ↓reduceIte]
  rw [RM.bind_ok h3, RM.bind_ok h4]
  rfl

theorem spineW_pi_miss_any
    (hk : ∀ x σ, k.defeq d x x σ = .ok (true, σ)) (hkE : ∀ x σ, k.defeqE d x x σ = .ok (true, σ))
    {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (false, σ))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hwf : σ₁.store.WF2)
    (hbm : ∀ c, σ₁.store.viewE? dom = some (.bvar c) → domMatchSl σ₁.store dom acc ta = false)
    (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂)) (h3 : defeqArgH k fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineWHF2 on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body (acc.push a) rest σ₃ := by
  cases hm : domMatchSl σ₁.store dom acc ta with
  | false => exact spineW_pi_miss on probe put bodyW k fe d hv hc h1 hm h2 h3
  | true =>
    have hnb : ∀ c, σ₁.store.viewE? dom ≠ some (.bvar c) := by
      intro c hc'
      rw [hbm c hc'] at hm
      cases hm
    obtain ⟨rfl, rfl⟩ := instListRevHF2_hit hwf hnb hm h2
    obtain ⟨-, rfl⟩ := defeqArgH_self hk hkE h3
    exact spineW_pi_hit on probe put bodyW k fe d hv hc h1 hm

/-! ## The body's clauses -/

/-- The app clause, from the head's type. -/
theorem bodyW_app (L : Lim2) (eager : Bool) {e : Handle} {f a hd : Handle} {args : List Handle} {σ σ₁ : RState} {tf : Handle}
    (hv : σ.store.viewE? e = some (.app f a)) (hh : Red.appFnS σ.store e = some hd)
    (ha : Red.appArgsAccS σ.store e [] = some args) (hinf : k.infer d hd σ = .ok (tf, σ₁)) :
    inferBodyWHF2 L eager k fe d e σ = inferSpineAHF2 (!eager) (keptTypeH eager) (putUMF2 L fe eager .infer)
      (inferLamKH eager fe fun d W a => inferLamWHF2 (probeU fe eager .infer) k d W a) k fe d e tf args σ₁ := by
  delta inferBodyWHF2
  rw [RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  delta getAppFnH getAppArgsH Red.appFn Red.appArgs
  rw [RM.bind_ok (Red.readS_ok.2 ⟨hh, rfl⟩), RM.bind_ok (Red.readS_ok.2 ⟨ha, rfl⟩), RM.bind_ok hinf]

end

theorem spineW_pi_miss_knot (on : Bool) (probe : Handle → RM (Option Handle)) (put : Handle → Handle → RM Unit)
    (bodyW : Nat → Handle → Handle → RM (Handle × Bool)) (L : Lim2) (fe : EnvV) (B : Bodies) (n : Nat) (e : Bool) (d : Nat)
    {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (false, σ))
    (h1 : (knotHF2 L fe B n e).infer d a σ = .ok (ta, σ₁)) (hwf : σ₁.store.WF2)
    (hbm : ∀ c, σ₁.store.viewE? dom = some (.bvar c) → domMatchSl σ₁.store dom acc ta = false)
    (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂))
    (h3 : defeqArgH (knotHF2 L fe B n e) fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineWHF2 on probe put bodyW (knotHF2 L fe B n e) fe d ty acc (a :: rest) σ =
      inferSpineWHF2 on probe put bodyW (knotHF2 L fe B n e) fe d body (acc.push a) rest σ₃ := by
  obtain ⟨m, rfl⟩ := knot_level_of_infer h1
  exact spineW_pi_miss_any on probe put bodyW _ fe d (knot_defeq_self L fe B m e d) (knot_defeqE_self L fe B m e d) hv hc h1 hwf hbm h2 h3

end ConLecheX86.F2.Prove.F7.Infer.Body.App
