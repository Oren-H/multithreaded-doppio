import ConLecheX86.Prove.F11.ExtKeep.Replace
import ConLecheX86.Prove.F11.ExtKeep.Shared
import ConLecheX86.F2.Prove.F11.ExtKeep.Shared
import ConLecheX86.Prove.F11.Drv.ReplaceDeclKeep
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Shared
namespace ConLecheX86.F2.Prove.F11.ExtKeep.Replace
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Replace
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Shared

variable (T : TierI)

theorem dkx_viewLsLen (h : Handle) : DKX (@Ind.viewLsLen RState T.I h) := by unfold Ind.viewLsLen; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewLsLen)

/-- The two interns and the application spine the walks build. -/
theorem dkx_internLetEE (ty v b : Handle) : DKX (@internLetEEF2 RState T.I ty v b) := DKA.dkx_intern T _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLetEE)
theorem dkx_internProjE (n : Handle) (i : Nat) (e : Handle) : DKX (@internProjEF2 RState T.I n i e) :=
  DKA.dkx_intern T _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internProjE)

theorem dkx_mkAppN : ∀ (as : List Handle) (f : Handle), DKX (@mkAppNF2 RState T.I f as) := by
  intro as
  induction as with
  | nil => intro f; (first | rw [@mkAppNF2.eq_1 RState T.I] | rw [@mkAppNF2.eq_2 RState T.I] | rw [@mkAppNF2.eq_3 RState T.I] | rw [@mkAppNF2.eq_4 RState T.I] | rw [@mkAppNF2.eq_5 RState T.I] | rw [@mkAppNF2.eq_6 RState T.I] | rw [mkAppNF2]); dkY
  | cons a as ih => intro f; (first | rw [@mkAppNF2.eq_1 RState T.I] | rw [@mkAppNF2.eq_2 RState T.I] | rw [@mkAppNF2.eq_3 RState T.I] | rw [@mkAppNF2.eq_4 RState T.I] | rw [@mkAppNF2.eq_5 RState T.I] | rw [@mkAppNF2.eq_6 RState T.I] | rw [mkAppNF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_mkAppN)

/-! ## The whole-application replacement (`replaceApps`) -/

theorem dkx_phApp (b : Nat) : ∀ (n : Nat) (e : Handle), DKX (@phApp? RState T.I b e n) := by
  intro n
  induction n with
  | zero => intro e; unfold phApp?; dkY
  | succ n ih => intro e; unfold phApp?; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_phApp)

theorem dkx_nestCanonSub (names : List Handle) (us : Handle) (n : Nat) (c v : Handle) :
    DKX (@nestCanonSubF2 RState T.I names us n c v) := by
  unfold nestCanonSubF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCanonSub)

theorem dkx_appHole (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) :
    DKX (@appHole?F2 RState T.I names us b n e) := by
  unfold appHole?F2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_appHole)

theorem dkx_replaceAppsGo (names : List Handle) (us : Handle) (b n : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKX (@replaceAppsGoF2 RState T.I names us b n memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; (first | rw [@replaceAppsGoF2.eq_1 RState T.I] | rw [@replaceAppsGoF2.eq_2 RState T.I] | rw [@replaceAppsGoF2.eq_3 RState T.I] | rw [@replaceAppsGoF2.eq_4 RState T.I] | rw [@replaceAppsGoF2.eq_5 RState T.I] | rw [@replaceAppsGoF2.eq_6 RState T.I] | rw [replaceAppsGoF2]); dkY
  | succ fuel ih => intro memo h; (first | rw [@replaceAppsGoF2.eq_1 RState T.I] | rw [@replaceAppsGoF2.eq_2 RState T.I] | rw [@replaceAppsGoF2.eq_3 RState T.I] | rw [@replaceAppsGoF2.eq_4 RState T.I] | rw [@replaceAppsGoF2.eq_5 RState T.I] | rw [@replaceAppsGoF2.eq_6 RState T.I] | rw [replaceAppsGoF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceAppsGo)

theorem dkx_replaceApps (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) :
    DKX (@replaceAppsF2 RState T.I names us b n e) := by
  unfold replaceAppsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceApps)

/-! ## The free-variable replacement at the key map (`replaceFVars (.keyMap ds holes)`) -/

theorem dkx_fvMapAt_keyMap (ds holes : List Handle) (i : Nat) :
    DKX (@fvMapAtF2 RState T.I (.keyMap ds holes) i) := by
  unfold fvMapAtF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvMapAt_keyMap)

theorem dkx_replaceFVarsGo_keyMap (ds holes : List Handle) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKX (@replaceFVarsGoF2 RState T.I (.keyMap ds holes) memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGoF2; dkY
  | succ fuel ih => intro memo h; unfold replaceFVarsGoF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVarsGo_keyMap)

theorem dkx_replaceFVars_keyMap (ds holes : List Handle) (e : Handle) :
    DKX (@replaceFVarsF2 RState T.I (.keyMap ds holes) e) := by
  unfold replaceFVarsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVars_keyMap)

theorem dkx_replaceFVarsGo_of (f : FvMap) (hf : ∀ i, DKX (@fvMapAtF2 RState T.I f i)) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKX (@replaceFVarsGoF2 RState T.I f memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGoF2; dkY
  | succ fuel ih => intro memo h; unfold replaceFVarsGoF2; dkY

theorem dkx_replaceFVars_of (f : FvMap) (hf : ∀ i, DKX (@fvMapAtF2 RState T.I f i)) (e : Handle) :
    DKX (@replaceFVarsF2 RState T.I f e) := by
  have hg := dkx_replaceFVarsGo_of T f hf
  unfold replaceFVarsF2; dkY

theorem dkx_nestHoleImg : ∀ (n : Nat) (ctx : NestCtx) (prog : List NestHole) (i : Nat),
    DKX (@nestHoleImgF2 RState T.I ctx prog n i) := by
  intro n
  induction n with
  | zero => intro ctx prog i; unfold nestHoleImgF2; dkY
  | succ n ih =>
    intro ctx prog i
    have hf : ∀ j, DKX (@fvMapAtF2 RState T.I (.holeImg ctx prog n) j) := by
      intro j; unfold fvMapAtF2; dkY
    have hr := dkx_replaceFVars_of T (.holeImg ctx prog n) hf
    unfold nestHoleImgF2
    try dsimp only
    dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestHoleImg)

theorem dkx_fvMapAt (f : FvMap) (i : Nat) : DKX (@fvMapAtF2 RState T.I f i) := by
  cases f with
  | holeImg ctx prog n => unfold fvMapAtF2; dkY
  | keyMap ds holes => exact dkx_fvMapAt_keyMap T ds holes i
  | erase => unfold fvMapAtF2; dkY
  | canon pfvs => unfold fvMapAtF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvMapAt)

theorem dkx_replaceFVarsGo (f : FvMap) (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) :
    DKX (@replaceFVarsGoF2 RState T.I f memo fuel h) :=
  dkx_replaceFVarsGo_of T f (dkx_fvMapAt T f) fuel memo h
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVarsGo)

theorem dkx_replaceFVars (f : FvMap) (e : Handle) : DKX (@replaceFVarsF2 RState T.I f e) :=
  dkx_replaceFVars_of T f (dkx_fvMapAt T f) e
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVars)

/-! ## A seed, and the seeds -/

theorem dkx_nestSeedOf (ctx : NestCtx) (holes : List Handle) (I us : Handle) (ds : List Handle) (nPc : Nat) :
    DKX (@nestSeedOfF2 RState T.I ctx holes I us ds nPc) := by
  unfold nestSeedOfF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestSeedOf)

/-- **`classSeeds` keeps the three declaration words** — the binder `h_seeds` of `dkx_checkBlockPass`, word for word. -/
theorem dkx_classSeeds : ∀ (ctx : NestCtx) (holes : List Handle) (ms : List TargetMajor),
    DKX (@classSeedsF2 RState T.I ctx holes ms) := by
  intro ctx holes ms
  induction ms with
  | nil => (first | rw [@classSeedsF2.eq_1 RState T.I] | rw [@classSeedsF2.eq_2 RState T.I] | rw [@classSeedsF2.eq_3 RState T.I] | rw [@classSeedsF2.eq_4 RState T.I] | rw [@classSeedsF2.eq_5 RState T.I] | rw [@classSeedsF2.eq_6 RState T.I] | rw [classSeedsF2]); dkY
  | cons m ms ih => (first | rw [@classSeedsF2.eq_1 RState T.I] | rw [@classSeedsF2.eq_2 RState T.I] | rw [@classSeedsF2.eq_3 RState T.I] | rw [@classSeedsF2.eq_4 RState T.I] | rw [@classSeedsF2.eq_5 RState T.I] | rw [@classSeedsF2.eq_6 RState T.I] | rw [classSeedsF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classSeeds)

end ConLecheX86.F2.Prove.F11.ExtKeep.Replace
