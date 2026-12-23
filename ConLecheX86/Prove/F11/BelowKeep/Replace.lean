import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.Prove.F11.Drv.ReplaceDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Replace

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared

variable (T : TierI)

theorem dkx_viewLsLen (h : Handle) : DKX (@Ind.viewLsLen RState T.I h) := by unfold Ind.viewLsLen; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewLsLen)

/-- The two interns and the application spine the walks build. -/
theorem dkx_internLetEE (ty v b : Handle) : DKX (@internLetEE RState T.I ty v b) := dkx_intern T _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLetEE)
theorem dkx_internProjE (n : Handle) (i : Nat) (e : Handle) : DKX (@internProjE RState T.I n i e) :=
  dkx_intern T _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internProjE)

theorem dkx_mkAppN : ∀ (as : List Handle) (f : Handle), DKX (@mkAppN RState T.I f as) := by
  intro as
  induction as with
  | nil => intro f; unfold mkAppN; dkY
  | cons a as ih => intro f; unfold mkAppN; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_mkAppN)

/-! ## The whole-application replacement (`replaceApps`) -/

theorem dkx_phApp (b : Nat) : ∀ (n : Nat) (e : Handle), DKX (@phApp? RState T.I b e n) := by
  intro n
  induction n with
  | zero => intro e; unfold phApp?; dkY
  | succ n ih => intro e; unfold phApp?; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_phApp)

theorem dkx_nestCanonSub (names : List Handle) (us : Handle) (n : Nat) (c v : Handle) :
    DKX (@nestCanonSub RState T.I names us n c v) := by
  unfold nestCanonSub; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCanonSub)

theorem dkx_appHole (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) :
    DKX (@appHole? RState T.I names us b n e) := by
  unfold appHole?; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_appHole)

theorem dkx_replaceAppsGo (names : List Handle) (us : Handle) (b n : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKX (@replaceAppsGo RState T.I names us b n memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceAppsGo; dkY
  | succ fuel ih => intro memo h; unfold replaceAppsGo; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceAppsGo)

theorem dkx_replaceApps (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) :
    DKX (@replaceApps RState T.I names us b n e) := by
  unfold replaceApps; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceApps)

/-! ## The free-variable replacement at the key map (`replaceFVars (.keyMap ds holes)`) -/

theorem dkx_fvMapAt_keyMap (ds holes : List Handle) (i : Nat) :
    DKX (@fvMapAt RState T.I (.keyMap ds holes) i) := by
  unfold fvMapAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvMapAt_keyMap)

theorem dkx_replaceFVarsGo_keyMap (ds holes : List Handle) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKX (@replaceFVarsGo RState T.I (.keyMap ds holes) memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGo; dkY
  | succ fuel ih => intro memo h; unfold replaceFVarsGo; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVarsGo_keyMap)

theorem dkx_replaceFVars_keyMap (ds holes : List Handle) (e : Handle) :
    DKX (@replaceFVars RState T.I (.keyMap ds holes) e) := by
  unfold replaceFVars; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVars_keyMap)

theorem dkx_replaceFVarsGo_of (f : FvMap) (hf : ∀ i, DKX (@fvMapAt RState T.I f i)) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKX (@replaceFVarsGo RState T.I f memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGo; dkY
  | succ fuel ih => intro memo h; unfold replaceFVarsGo; dkY

theorem dkx_replaceFVars_of (f : FvMap) (hf : ∀ i, DKX (@fvMapAt RState T.I f i)) (e : Handle) :
    DKX (@replaceFVars RState T.I f e) := by
  have hg := dkx_replaceFVarsGo_of T f hf
  unfold replaceFVars; dkY

theorem dkx_nestHoleImg : ∀ (n : Nat) (ctx : NestCtx) (prog : List NestHole) (i : Nat),
    DKX (@nestHoleImg RState T.I ctx prog n i) := by
  intro n
  induction n with
  | zero => intro ctx prog i; unfold nestHoleImg; dkY
  | succ n ih =>
    intro ctx prog i
    have hf : ∀ j, DKX (@fvMapAt RState T.I (.holeImg ctx prog n) j) := by
      intro j; unfold fvMapAt; dkY
    have hr := dkx_replaceFVars_of T (.holeImg ctx prog n) hf
    unfold nestHoleImg
    try dsimp only
    dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestHoleImg)

theorem dkx_fvMapAt (f : FvMap) (i : Nat) : DKX (@fvMapAt RState T.I f i) := by
  cases f with
  | holeImg ctx prog n => unfold fvMapAt; dkY
  | keyMap ds holes => exact dkx_fvMapAt_keyMap T ds holes i
  | erase => unfold fvMapAt; dkY
  | canon pfvs => unfold fvMapAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvMapAt)

theorem dkx_replaceFVarsGo (f : FvMap) (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) :
    DKX (@replaceFVarsGo RState T.I f memo fuel h) :=
  dkx_replaceFVarsGo_of T f (dkx_fvMapAt T f) fuel memo h
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVarsGo)

theorem dkx_replaceFVars (f : FvMap) (e : Handle) : DKX (@replaceFVars RState T.I f e) :=
  dkx_replaceFVars_of T f (dkx_fvMapAt T f) e
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVars)

/-! ## A seed, and the seeds -/

theorem dkx_nestSeedOf (ctx : NestCtx) (holes : List Handle) (I us : Handle) (ds : List Handle) (nPc : Nat) :
    DKX (@nestSeedOf RState T.I ctx holes I us ds nPc) := by
  unfold nestSeedOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestSeedOf)

/-- **`classSeeds` keeps the three declaration words** — the binder `h_seeds` of `dkx_checkBlockPass`, word for word. -/
theorem dkx_classSeeds : ∀ (ctx : NestCtx) (holes : List Handle) (ms : List TargetMajor),
    DKX (@classSeeds RState T.I ctx holes ms) := by
  intro ctx holes ms
  induction ms with
  | nil => unfold classSeeds; dkY
  | cons m ms ih => unfold classSeeds; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classSeeds)

end ConLecheX86.Prove.F11.BelowKeep.Replace
