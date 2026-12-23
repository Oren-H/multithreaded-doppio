import ConLecheX86.Prove.F11.Drv.ClassesCtorsDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepRepl

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepShared ConLecheX86.Prove.F11.Drv.DeclKeepPB
open ConLecheX86.Prove.F11.Drv.DeclKeepCC

variable (T : TierI)

/-! ## The whole-application replacement (`replaceApps`) -/

theorem dk_phApp (b : Nat) : ∀ (n : Nat) (e : Handle), DK (@phApp? RState T.I b e n) := by
  intro n
  induction n with
  | zero => intro e; unfold phApp?; dkA
  | succ n ih => intro e; unfold phApp?; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_phApp)

theorem dk_nestCanonSub (names : List Handle) (us : Handle) (n : Nat) (c v : Handle) :
    DK (@nestCanonSub RState T.I names us n c v) := by
  unfold nestCanonSub; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCanonSub)

theorem dk_appHole (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) :
    DK (@appHole? RState T.I names us b n e) := by
  unfold appHole?; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_appHole)

theorem dk_replaceAppsGo (names : List Handle) (us : Handle) (b n : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DK (@replaceAppsGo RState T.I names us b n memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceAppsGo; dkA
  | succ fuel ih => intro memo h; unfold replaceAppsGo; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_replaceAppsGo)

theorem dk_replaceApps (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) :
    DK (@replaceApps RState T.I names us b n e) := by
  unfold replaceApps; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_replaceApps)

/-! ## The free-variable replacement at the key map (`replaceFVars (.keyMap ds holes)`) -/

theorem dk_fvMapAt_keyMap (ds holes : List Handle) (i : Nat) :
    DK (@fvMapAt RState T.I (.keyMap ds holes) i) := by
  unfold fvMapAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvMapAt_keyMap)

theorem dk_replaceFVarsGo_keyMap (ds holes : List Handle) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DK (@replaceFVarsGo RState T.I (.keyMap ds holes) memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGo; dkA
  | succ fuel ih => intro memo h; unfold replaceFVarsGo; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_replaceFVarsGo_keyMap)

theorem dk_replaceFVars_keyMap (ds holes : List Handle) (e : Handle) :
    DK (@replaceFVars RState T.I (.keyMap ds holes) e) := by
  unfold replaceFVars; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_replaceFVars_keyMap)

theorem dk_replaceFVarsGo_of (f : FvMap) (hf : ∀ i, DK (@fvMapAt RState T.I f i)) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DK (@replaceFVarsGo RState T.I f memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGo; dkA
  | succ fuel ih => intro memo h; unfold replaceFVarsGo; dkA

theorem dk_replaceFVars_of (f : FvMap) (hf : ∀ i, DK (@fvMapAt RState T.I f i)) (e : Handle) :
    DK (@replaceFVars RState T.I f e) := by
  have hg := dk_replaceFVarsGo_of T f hf
  unfold replaceFVars; dkA

theorem dk_nestHoleImg : ∀ (n : Nat) (ctx : NestCtx) (prog : List NestHole) (i : Nat),
    DK (@nestHoleImg RState T.I ctx prog n i) := by
  intro n
  induction n with
  | zero => intro ctx prog i; unfold nestHoleImg; dkA
  | succ n ih =>
    intro ctx prog i
    have hf : ∀ j, DK (@fvMapAt RState T.I (.holeImg ctx prog n) j) := by
      intro j; unfold fvMapAt; dkA
    have hr := dk_replaceFVars_of T (.holeImg ctx prog n) hf
    unfold nestHoleImg
    try dsimp only
    dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestHoleImg)

theorem dk_fvMapAt (f : FvMap) (i : Nat) : DK (@fvMapAt RState T.I f i) := by
  cases f with
  | holeImg ctx prog n => unfold fvMapAt; dkA
  | keyMap ds holes => exact dk_fvMapAt_keyMap T ds holes i
  | erase => unfold fvMapAt; dkA
  | canon pfvs => unfold fvMapAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvMapAt)

theorem dk_replaceFVarsGo (f : FvMap) (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) :
    DK (@replaceFVarsGo RState T.I f memo fuel h) :=
  dk_replaceFVarsGo_of T f (dk_fvMapAt T f) fuel memo h
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_replaceFVarsGo)

theorem dk_replaceFVars (f : FvMap) (e : Handle) : DK (@replaceFVars RState T.I f e) :=
  dk_replaceFVars_of T f (dk_fvMapAt T f) e
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_replaceFVars)

/-! ## A seed, and the seeds -/

theorem dk_nestSeedOf (ctx : NestCtx) (holes : List Handle) (I us : Handle) (ds : List Handle) (nPc : Nat) :
    DK (@nestSeedOf RState T.I ctx holes I us ds nPc) := by
  unfold nestSeedOf; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestSeedOf)

/-- **`classSeeds` keeps the three declaration words** — the binder `h_seeds` of `dk_checkBlockPass`, word for word. -/
theorem dk_classSeeds : ∀ (ctx : NestCtx) (holes : List Handle) (ms : List TargetMajor),
    DK (@classSeeds RState T.I ctx holes ms) := by
  intro ctx holes ms
  induction ms with
  | nil => unfold classSeeds; dkA
  | cons m ms ih => unfold classSeeds; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classSeeds)

end ConLecheX86.Prove.F11.Drv.DeclKeepRepl
