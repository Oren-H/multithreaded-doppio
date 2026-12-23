import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The variables, one at a time -/

section Gen

variable {σ : Type} [IndCtx σ]

/-- The rest of `iotaBVars rP n` after the variables `acc` are made, from position `i`. -/
noncomputable def bvRest (rP n i : Nat) (acc : List Handle) : AM σ (List Handle) := do
  let rest ← iotaBVarsF2 rP n i
  pure (acc ++ rest)

theorem bvRest_start (rP n : Nat) : (bvRest rP n 0 [] : AM σ (List Handle)) = iotaBVarsF2 rP n 0 := by
  simp only [bvRest, List.nil_append, bind_pure]

theorem bvRest_step {rP n i : Nat} {acc : List Handle} {s s' : σ} {b : Handle} (hi : i < n)
    (h : (internBVarEF2 (rP - 1 - i) : AM σ Handle) s = .ok (b, s')) :
    (bvRest rP n i acc : AM σ (List Handle)) s = (bvRest rP n (i + 1) (acc ++ [b]) : AM σ (List Handle)) s' := by
  have e : (bvRest rP n i acc : AM σ (List Handle)) =
      (internBVarEF2 (rP - 1 - i) >>= fun b => (bvRest rP n (i + 1) (acc ++ [b]) : AM σ (List Handle))) := by
    unfold bvRest
    rw [iotaBVarsF2, if_pos hi]
    simp only [bind_assoc, pure_bind, List.append_assoc, List.singleton_append]
  rw [e]
  show (do let p ← (internBVarEF2 (rP - 1 - i) : AM σ Handle) s; (bvRest rP n (i + 1) (acc ++ [p.1]) : AM σ _) p.2) = _
  rw [h]; rfl

theorem bvRest_done {rP n i : Nat} {acc : List Handle} (s : σ) (hi : ¬ i < n) :
    (bvRest rP n i acc : AM σ (List Handle)) s = .ok (acc, s) := by
  unfold bvRest
  rw [iotaBVarsF2, if_neg hi]
  simp only [pure_bind, List.append_nil]; rfl

end Gen

variable (T : TierI)

/-! ## Reads at the tier -/

theorem tier_viewLs {σ : RState} {us : Handle} {vs : List Handle} (hv : σ.store.viewLs? us = some vs) :
    @viewLs RState T.I us σ = .ok (vs, σ) := by
  simp only [viewLs, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]

theorem instLPFast_ok {σ σ' : RState} {ks : List Handle} {us e : Handle} {vs : List Handle} {v : Handle}
    (hv : σ.store.viewLs? us = some vs)
    (h : (@runStoreW RState T.I _ (instLPWTF2 (fun _ _ => true) · ks vs e)) σ = .ok (v, σ')) :
    (@instLPFastF2 RState T.I coreWalkFuel ks us e) σ = .ok (v, σ') := by
  unfold instLPFastF2
  rw [RM.bind_ok (tier_viewLs T hv)]
  exact h

/-! ## `iotaPartsAt`, the steps -/

/-- The levels, the parameters and the type at the levels; the first strip finds no `cnP` binders: no parts. -/
theorem ipa_none0 {cv : CValH} {cnP mI rP : Nat} {rl : RecRuleH} {s0 s1 s2 s3 s4 : RState} {lvls ty : Handle}
    {params : List Handle}
    (h1 : @ctorLevelsAtMkF2 RState T.I rl cv.levelParams s0 = .ok (lvls, s1))
    (h2 : @iotaParamsAtF2 RState T.I rl rP cnP s1 = .ok (params, s2))
    (h3 : @instLPFastF2 RState T.I coreWalkFuel cv.levelParams lvls cv.type s2 = .ok (ty, s3))
    (h4 : @stripPis RState T.I cnP ty s3 = .ok (none, s4)) :
    @iotaPartsAtF2 RState T.I cv cnP mI rP rl s0 = .ok (none, s4) := by
  unfold iotaPartsAtF2
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3, RM.bind_ok h4]; rfl

/-- The first strip finds them: the body's part. -/
theorem ipa_some0 {cv : CValH} {cnP mI rP : Nat} {rl : RecRuleH} {s0 s1 s2 s3 s4 : RState} {lvls ty b : Handle}
    {params pd : List Handle}
    (h1 : @ctorLevelsAtMkF2 RState T.I rl cv.levelParams s0 = .ok (lvls, s1))
    (h2 : @iotaParamsAtF2 RState T.I rl rP cnP s1 = .ok (params, s2))
    (h3 : @instLPFastF2 RState T.I coreWalkFuel cv.levelParams lvls cv.type s2 = .ok (ty, s3))
    (h4 : @stripPis RState T.I cnP ty s3 = .ok (some (pd, b), s4)) :
    @iotaPartsAtF2 RState T.I cv cnP mI rP rl s0 = @iotaPartsAtBodyF2 RState T.I cnP mI rP rl lvls params pd b s4 := by
  unfold iotaPartsAtF2
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3, RM.bind_ok h4]

/-- The second strip finds no `nfields` binders: no parts. -/
theorem ipb_none {cnP mI rP : Nat} {rl : RecRuleH} {lvls b body : Handle} {params pd : List Handle}
    {s4 s5 s6 : RState}
    (h5 : @instantiateLiftFastF2 RState T.I coreWalkFuel b params.toArray 0 s4 = .ok (body, s5))
    (h6 : @stripPis RState T.I rl.nfields body s5 = .ok (none, s6)) :
    @iotaPartsAtBodyF2 RState T.I cnP mI rP rl lvls params pd b s4 = .ok (none, s6) := by
  unfold iotaPartsAtBodyF2
  rw [RM.bind_ok h5, RM.bind_ok h6]; rfl

/-- **The parts**: the fields' domains, the conclusion's arguments behind the parameters, under the guard. -/
theorem ipb_some {cnP mI rP : Nat} {rl : RecRuleH} {lvls b body concl : Handle} {params pd fd args : List Handle}
    {s4 s5 s6 : RState}
    (h5 : @instantiateLiftFastF2 RState T.I coreWalkFuel b params.toArray 0 s4 = .ok (body, s5))
    (h6 : @stripPis RState T.I rl.nfields body s5 = .ok (some (fd, concl), s6))
    (h7 : @getAppArgs RState T.I coreWalkFuel concl s6 = .ok (args, s6)) :
    @iotaPartsAtBodyF2 RState T.I cnP mI rP rl lvls params pd b s4 =
      .ok ((if params.length = cnP ∧ rP ≤ mI ∧ (args.drop cnP).length = mI - rP then
        some (⟨fd, args.drop cnP, lvls, params⟩, pd) else none), s6) := by
  unfold iotaPartsAtBodyF2
  rw [RM.bind_ok h5, RM.bind_ok h6]
  dsimp only
  rw [RM.bind_ok h7]
  by_cases c1 : params.length = cnP <;> by_cases c2 : rP ≤ mI <;>
    by_cases c3 : (args.drop cnP).length = mI - rP <;> simp only [c1, c2, c3, ↓reduceIte, and_self, and_true,
      true_and, and_false, false_and] <;> rfl

/-! ## The levels and the parameters by the rule's fire -/

theorem ctorLevels_plain {rl : RecRuleH} (hf : rl.fire = .plain) (lps : List Handle) :
    @ctorLevelsAtMkF2 RState T.I rl lps = @paramLevelsMkF2 RState T.I lps := by
  unfold ctorLevelsAtMkF2; rw [hf]

theorem ctorLevels_levels {rl : RecRuleH} {lv : List Handle} (hf : rl.fire = .levels lv) (lps : List Handle) :
    @ctorLevelsAtMkF2 RState T.I rl lps = @internLsNodeMkF2 RState T.I lv := by
  unfold ctorLevelsAtMkF2; rw [hf]

theorem ctorLevels_nested {rl : RecRuleH} {lv pins : List Handle} (hf : rl.fire = .nested lv pins)
    (lps : List Handle) : @ctorLevelsAtMkF2 RState T.I rl lps = @internLsNodeMkF2 RState T.I lv := by
  unfold ctorLevelsAtMkF2; rw [hf]

theorem params_nested {rl : RecRuleH} {lv pins : List Handle} (hf : rl.fire = .nested lv pins) (rP cnP : Nat)
    (s : RState) : @iotaParamsAtF2 RState T.I rl rP cnP s = .ok (pins, s) := by
  unfold iotaParamsAtF2; rw [hf]; rfl

theorem params_bvars {rl : RecRuleH} (hf : ∀ lv pins, rl.fire ≠ .nested lv pins) (rP cnP : Nat) :
    @iotaParamsAtF2 RState T.I rl rP cnP = @iotaBVarsF2 RState T.I rP (min cnP rP) 0 := by
  unfold iotaParamsAtF2
  cases h : rl.fire with
  | nested lv pins => exact absurd h (hf lv pins)
  | plain => rfl
  | levels lv => rfl

end ConLecheX86.F2.Prove.F11.Iota.PA
