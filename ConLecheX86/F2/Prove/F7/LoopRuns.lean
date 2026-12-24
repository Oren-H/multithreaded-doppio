import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Prove.F7.LoopC

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Loop
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

noncomputable section Runs

open ConLecheX86.Link.M3c.PropRdL

variable (eager : Bool) (k : KnotH) (fe : EnvV) (UW : Nat → Option Nat → H → RM (Option (H × Nat))) (coded : H → Bool) (d : Nat)

/-- The first side is unfolded; `r` is the other side's rank. -/
def contA (r : Nat) (a b : Handle) : RM LazyStepH := do
  lazyUnfoldAF2 k UW d (← limitH fe coded r b) a b

/-- The second side is unfolded; `r` is the other side's rank. -/
def contB (r : Nat) (a b : Handle) : RM LazyStepH := do
  lazyUnfoldBF2 k UW d (← limitH fe coded r a) a b

/-- Equal hints, no spine answer: the two fields where both heads are one projection function, else both sides. -/
def contS (a b : Handle) : RM LazyStepH := do
  let ga ← Red.appFn a
  let gb ← Red.appFn b
  match ← (if ga = gb then lazyStepH.headLamValueH fe ga else pure none) with
  | some v =>
    match ← projFieldHF2 k fe eager d a b v with
    | some r => pure (.done r 1)
    | none => lazyStepH.bothF2 k UW d a b
  | none => lazyStepH.bothF2 k UW d a b

variable {eager k fe UW coded d}

theorem ls_ff {a b : Handle} {σ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) : lazyStepHF2 eager k fe UW coded d a b σ = .ok (.unknown, σ) := by
  unfold lazyStepHF2; rm_simp [ha, hb] <;> try rfl

theorem ls_tf_lit {a b b' : Handle} {σ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (some b', σ₁)) :
    lazyStepHF2 eager k fe UW coded d a b σ = lazyQuickHF2 k d 0 a b' σ₁ := by
  unfold lazyStepHF2; rm_simp [ha, hb, hx] <;> try rfl

theorem ls_tf_proj {a b b' : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (none, σ₀))
    (hp : headIsProjH b σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d b σ₀ = .ok (b', σ₁)) (hne : b' ≠ b) :
    lazyStepHF2 eager k fe UW coded d a b σ = lazyQuickHF2 k d 0 a b' σ₁ := by
  unfold lazyStepHF2 tryUnfoldProjAppH; rm_simp [ha, hb, hx, hp, hw, hne] <;> try rfl

theorem ls_tf_same {a b : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (none, σ₀))
    (hp : headIsProjH b σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d b σ₀ = .ok (b, σ₁)) :
    lazyStepHF2 eager k fe UW coded d a b σ = contA k fe UW coded d 0 a b σ₁ := by
  unfold lazyStepHF2 tryUnfoldProjAppH contA; rm_simp [ha, hb, hx, hp, hw] <;> try rfl

theorem ls_tf_np {a b : Handle} {σ σ₀ : RState} (ha : unfoldableHeadH fe a σ = .ok (true, σ))
    (hb : unfoldableHeadH fe b σ = .ok (false, σ)) (hx : Red.strOfListExpandHF2 fe b a σ = .ok (none, σ₀))
    (hp : headIsProjH b σ₀ = .ok (false, σ₀)) :
    lazyStepHF2 eager k fe UW coded d a b σ = contA k fe UW coded d 0 a b σ₀ := by
  unfold lazyStepHF2 tryUnfoldProjAppH contA; rm_simp [ha, hb, hx, hp] <;> try rfl

theorem ls_ft_lit {a b a' : Handle} {σ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (some a', σ₁)) :
    lazyStepHF2 eager k fe UW coded d a b σ = lazyQuickHF2 k d 0 a' b σ₁ := by
  unfold lazyStepHF2; rm_simp [ha, hb, hx] <;> try rfl

theorem ls_ft_proj {a b a' : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ₀))
    (hp : headIsProjH a σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d a σ₀ = .ok (a', σ₁)) (hne : a' ≠ a) :
    lazyStepHF2 eager k fe UW coded d a b σ = lazyQuickHF2 k d 0 a' b σ₁ := by
  unfold lazyStepHF2 tryUnfoldProjAppH; rm_simp [ha, hb, hx, hp, hw, hne] <;> try rfl

theorem ls_ft_same {a b : Handle} {σ σ₀ σ₁ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ₀))
    (hp : headIsProjH a σ₀ = .ok (true, σ₀)) (hw : k.whnfCore false d a σ₀ = .ok (a, σ₁)) :
    lazyStepHF2 eager k fe UW coded d a b σ = contB k fe UW coded d 0 a b σ₁ := by
  unfold lazyStepHF2 tryUnfoldProjAppH contB; rm_simp [ha, hb, hx, hp, hw] <;> try rfl

theorem ls_ft_np {a b : Handle} {σ σ₀ : RState} (ha : unfoldableHeadH fe a σ = .ok (false, σ))
    (hb : unfoldableHeadH fe b σ = .ok (true, σ)) (hx : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ₀))
    (hp : headIsProjH a σ₀ = .ok (false, σ₀)) :
    lazyStepHF2 eager k fe UW coded d a b σ = contB k fe UW coded d 0 a b σ₀ := by
  unfold lazyStepHF2 tryUnfoldProjAppH contB; rm_simp [ha, hb, hx, hp] <;> try rfl

theorem ls_tt_lt {a b : Handle} {σ : RState} {ha' hb' : ReducibilityHint}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = true) :
    lazyStepHF2 eager k fe UW coded d a b σ = contA k fe UW coded d (hintRank hb') a b σ := by
  unfold lazyStepHF2 contA; rm_simp [ha, hb, hha, hhb, hlt] <;> try rfl

theorem ls_tt_gt {a b : Handle} {σ : RState} {ha' hb' : ReducibilityHint}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = false) (hgt : ReducibilityHint.lt ha' hb' = true) :
    lazyStepHF2 eager k fe UW coded d a b σ = contB k fe UW coded d (hintRank ha') a b σ := by
  unfold lazyStepHF2 contB; rm_simp [ha, hb, hha, hhb, hlt, hgt] <;> try rfl

/-- Equal hints, the spine shortcut not taken (not both regular, or not the same head). -/
theorem ls_tt_nosp {a b : Handle} {σ : RState} {ha' hb' : ReducibilityHint} {same : Bool}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = false) (hgt : ReducibilityHint.lt ha' hb' = false)
    (hs : sameConstHeadsH a b σ = .ok (same, σ)) (hno : (ReducibilityHint.sameRegular ha' hb' && same) = false) :
    lazyStepHF2 eager k fe UW coded d a b σ = contS eager k fe UW d a b σ := by
  unfold lazyStepHF2 contS; rm_simp [ha, hb, hha, hhb, hlt, hgt, hs, hno] <;> try rfl

/-- Equal regular hints and the same head: the spine's answer. -/
theorem ls_tt_sp {a b : Handle} {σ σ₁ : RState} {ha' hb' : ReducibilityHint} {r : Bool}
    (ha : unfoldableHeadH fe a σ = .ok (true, σ)) (hb : unfoldableHeadH fe b σ = .ok (true, σ))
    (hha : headHintH fe a σ = .ok (ha', σ)) (hhb : headHintH fe b σ = .ok (hb', σ))
    (hlt : ReducibilityHint.lt hb' ha' = false) (hgt : ReducibilityHint.lt ha' hb' = false)
    (hs : sameConstHeadsH a b σ = .ok (true, σ)) (hsr : ReducibilityHint.sameRegular ha' hb' = true)
    (hsp : defeqSpineHF2 eager k fe d a b σ = .ok (r, σ₁)) :
    lazyStepHF2 eager k fe UW coded d a b σ = (if r then .ok (.done true 0, σ₁) else contS eager k fe UW d a b σ₁) := by
  unfold lazyStepHF2 contS; cases r <;> rm_simp [ha, hb, hha, hhb, hlt, hgt, hs, hsr, hsp] <;> try rfl

/-! The continuations' runs. -/

theorem lq_run {a b : Handle} {j : Nat} {σ σ₁ : RState} {o : Option Bool} (hq : quickDefEqHF2 k d a b σ = .ok (o, σ₁)) :
    lazyQuickHF2 k d j a b σ = .ok ((match o with | some v => .done v j | none => .cont a b j), σ₁) := by
  unfold lazyQuickHF2; rcases o with _ | _ <;> rm_simp [hq] <;> try rfl

theorem contA_lim {a b : Handle} {r : Nat} {σ : RState} {lim : Option Nat} (hl : limitH fe coded r b σ = .ok (lim, σ)) :
    contA k fe UW coded d r a b σ = lazyUnfoldAF2 k UW d lim a b σ := by
  unfold contA; rm_simp [hl] <;> try rfl

theorem contB_lim {a b : Handle} {r : Nat} {σ : RState} {lim : Option Nat} (hl : limitH fe coded r a σ = .ok (lim, σ)) :
    contB k fe UW coded d r a b σ = lazyUnfoldBF2 k UW d lim a b σ := by
  unfold contB; rm_simp [hl] <;> try rfl

theorem unfA_none {lim : Option Nat} {a b : Handle} {σ σ₁ : RState} (hu : UW d lim a σ = .ok (none, σ₁)) :
    lazyUnfoldAF2 k UW d lim a b σ = .ok (.unknown, σ₁) := by
  unfold lazyUnfoldAF2; rm_simp [hu] <;> try rfl

theorem unfA_some {lim : Option Nat} {a b a₃ : Handle} {j : Nat} {σ σ₁ : RState} (hu : UW d lim a σ = .ok (some (a₃, j), σ₁)) :
    lazyUnfoldAF2 k UW d lim a b σ = lazyQuickHF2 k d j a₃ b σ₁ := by
  unfold lazyUnfoldAF2; rm_simp [hu] <;> try rfl

theorem unfB_none {lim : Option Nat} {a b : Handle} {σ σ₁ : RState} (hu : UW d lim b σ = .ok (none, σ₁)) :
    lazyUnfoldBF2 k UW d lim a b σ = .ok (.unknown, σ₁) := by
  unfold lazyUnfoldBF2; rm_simp [hu] <;> try rfl

theorem unfB_some {lim : Option Nat} {a b b₃ : Handle} {j : Nat} {σ σ₁ : RState} (hu : UW d lim b σ = .ok (some (b₃, j), σ₁)) :
    lazyUnfoldBF2 k UW d lim a b σ = lazyQuickHF2 k d j a b₃ σ₁ := by
  unfold lazyUnfoldBF2; rm_simp [hu] <;> try rfl

theorem both_none {a b : Handle} {σ σ₁ : RState} (hua : UW d none a σ = .ok (none, σ₁)) : lazyStepH.bothF2 k UW d a b σ = .ok (.unknown, σ₁) := by
  unfold lazyStepH.bothF2; rm_simp [hua] <;> try rfl

theorem both_some_none {a b a₃ : Handle} {j : Nat} {σ σ₁ σ₂ : RState} (hua : UW d none a σ = .ok (some (a₃, j), σ₁))
    (hub : UW d none b σ₁ = .ok (none, σ₂)) : lazyStepH.bothF2 k UW d a b σ = .ok (.unknown, σ₂) := by
  unfold lazyStepH.bothF2; rm_simp [hua, hub] <;> try rfl

theorem both_some_some {a b a₃ b₃ : Handle} {j j' : Nat} {σ σ₁ σ₂ : RState} (hua : UW d none a σ = .ok (some (a₃, j), σ₁))
    (hub : UW d none b σ₁ = .ok (some (b₃, j'), σ₂)) : lazyStepH.bothF2 k UW d a b σ = lazyQuickHF2 k d 0 a₃ b₃ σ₂ := by
  unfold lazyStepH.bothF2; rm_simp [hua, hub] <;> try rfl

/-- The heads differ: both sides. -/
theorem contS_ne {a b ga gb : Handle} {σ : RState} (ha : Red.appFnS σ.store a = some ga) (hb : Red.appFnS σ.store b = some gb) (hne : ga ≠ gb) :
    contS eager k fe UW d a b σ = lazyStepH.bothF2 k UW d a b σ := by
  have h1 : Red.appFn a σ = .ok (ga, σ) := readS_run (f := (Red.appFnS · a)) ha
  have h2 : Red.appFn b σ = .ok (gb, σ) := readS_run (f := (Red.appFnS · b)) hb
  unfold contS; rm_simp [h1, h2, hne] <;> try rfl

theorem contS_nolam {a b g : Handle} {σ : RState} (ha : Red.appFnS σ.store a = some g) (hb : Red.appFnS σ.store b = some g)
    (hv : lazyStepH.headLamValueH fe g σ = .ok (none, σ)) : contS eager k fe UW d a b σ = lazyStepH.bothF2 k UW d a b σ := by
  have h1 : Red.appFn a σ = .ok (g, σ) := readS_run (f := (Red.appFnS · a)) ha
  have h2 : Red.appFn b σ = .ok (g, σ) := readS_run (f := (Red.appFnS · b)) hb
  unfold contS; rm_simp [h1, h2, hv] <;> try rfl

theorem contS_field {a b g v : Handle} {o : Option Bool} {σ σ₁ : RState} (ha : Red.appFnS σ.store a = some g) (hb : Red.appFnS σ.store b = some g)
    (hv : lazyStepH.headLamValueH fe g σ = .ok (some v, σ)) (hf : projFieldHF2 k fe eager d a b v σ = .ok (o, σ₁)) :
    contS eager k fe UW d a b σ = (match o with | some r => .ok (.done r 1, σ₁) | none => lazyStepH.bothF2 k UW d a b σ₁) := by
  have h1 : Red.appFn a σ = .ok (g, σ) := readS_run (f := (Red.appFnS · a)) ha
  have h2 : Red.appFn b σ = .ok (g, σ) := readS_run (f := (Red.appFnS · b)) hb
  unfold contS; cases o <;> rm_simp [h1, h2, hv, hf] <;> try rfl

/-! The limit. -/

/-- The other side is no application: no limit. -/
theorem lim_napp {r : Nat} {o : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? o = some v) (hn : ∀ f x, v ≠ .app f x) :
    limitH fe coded r o σ = .ok (none, σ) := by
  have h1 : viewE o σ = .ok (v, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩
  unfold limitH; cases v <;> first | (exact absurd rfl (hn _ _)) | (rm_simp [h1] <;> try rfl)

/-- An application whose head is no constant: the rank. -/
theorem lim_nconst {r : Nat} {o f x h : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? o = some (.app f x)) (hh : Red.appFnS σ.store o = some h)
    (hw : σ.store.viewE? h = some v) (hn : ∀ nm us, v ≠ .const nm us) : limitH fe coded r o σ = .ok (some r, σ) := by
  have h1 : viewE o σ = .ok (.app f x, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩
  have h2 := ConLecheX86.F2.Prove.F7.Step.headView_run hh hw
  unfold limitH; cases v <;> first | (exact absurd rfl (hn _ _)) | (rm_simp [h1, h2] <;> try rfl)

/-- An application of a constant: no limit where the constant is `Nat.succ` without levels or a coded name, else the rank. -/
theorem lim_const {r : Nat} {o f x h nm us : Handle} {nil : Bool} {σ : RState} (hv : σ.store.viewE? o = some (.app f x))
    (hh : Red.appFnS σ.store o = some h) (hw : σ.store.viewE? h = some (.const nm us)) (hl : levelsNilQH us σ = .ok (nil, σ)) :
    limitH fe coded r o σ = .ok ((if (wkIs fe nm .natSuccName && nil) || coded nm then none else some r), σ) := by
  have h1 : viewE o σ = .ok (.app f x, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩
  have h2 := ConLecheX86.F2.Prove.F7.Step.headView_run hh hw
  unfold limitH
  rm_simp [h1, h2]
  cases wkIs fe nm .natSuccName <;> cases coded nm <;> cases nil <;> rm_simp [hl] <;> try rfl

end Runs

end ConLecheX86.F2.Prove.F7.Loop
