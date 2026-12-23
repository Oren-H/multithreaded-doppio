import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.Nest.SpineLink146

open Kraken.X64

set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.SpineLink146

open ConLecheX86.Prove.F11.Nest.SpineLink146 (bindOkInv pureOkInv liveE_of_numArgsS)
open ConLecheX86.Prove.F5.Spine (numArgsS_app numArgsS_other app_kids)

section Gen

variable {I : IndCtx RState} (hI : ∀ s, I.store s = s.store)
include hI

theorem tagOf_danglingI {σ σ' : RState} {h : Handle} {tg : ETag} (hv : σ.store.viewE? h = none)
    (h0 : @tagOf RState I h σ = .ok (tg, σ')) : False := by
  simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure, Except.bind] at h0
  first
    | exact Except.noConfusion h0
    | cases h0
    | simp only [failDanglingE, fail, CheckError.exit, throw, throwThe, MonadExceptOf.throw,
        StateT.lift, ExceptT.lift, Function.comp_def, bind, Except.bind, pure, Except.pure] at h0
    | simp [failDanglingE, fail, CheckError.exit, throw, throwThe, MonadExceptOf.throw,
        StateT.lift, ExceptT.lift, Function.comp_def, bind, Except.bind, pure, Except.pure] at h0

theorem tagOf_appI {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @tagOf RState I h σ = .ok (.app, σ) := by
  simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem viewApp_appI {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @viewApp RState I h σ = .ok (some (f, a), σ) := by
  simp only [viewApp, getStore, hI, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem tagOf_otherI {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : ∃ tg, @tagOf RState I h σ = .ok (tg, σ) ∧ tg ≠ .app := by
  cases v with
  | app f a => exact absurd rfl (hna f a)
  | bvar => exact ⟨.bvar, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | fvar => exact ⟨.fvar, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | sort => exact ⟨.sort, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | const => exact ⟨.const, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | lam => exact ⟨.lam, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | forallE => exact ⟨.forallE, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | letE => exact ⟨.letE, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | natLit => exact ⟨.lit, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | strLit => exact ⟨.lit, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | proj => exact ⟨.proj, by simp only [tagOf, getStore, hI, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩

theorem numArgsS_of_getAppArgsI {σ : RState} (hwf : σ.store.WF) :
    ∀ (fuel : Nat) {h : Handle} {as : List Handle} {σ' : RState},
      @getAppArgs RState I fuel h σ = .ok (as, σ') →
      ∀ n : Nat, Red.numArgsS σ.store h n = some (n + as.length)
  | 0, h, as, σ', hga, n => by
      exfalso
      rw [@getAppArgs.eq_1 RState I] at hga
      first
        | exact Except.noConfusion hga
        | cases hga
        | simp only [fail, CheckError.exit, throw, throwThe, MonadExceptOf.throw, StateT.lift,
            ExceptT.lift, Function.comp_def, bind, Except.bind, pure, Except.pure] at hga
        | simp [fail, CheckError.exit, throw, throwThe, MonadExceptOf.throw, StateT.lift,
            ExceptT.lift, Function.comp_def, bind, Except.bind, pure, Except.pure] at hga
  | fuel + 1, h, as, σ', hga, n => by
      cases hv : σ.store.viewE? h with
      | none =>
          exfalso
          rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState I] at hga
          obtain ⟨tg, σ₂, h1, -⟩ := bindOkInv (m := @tagOf RState I h) hga
          exact tagOf_danglingI hI hv h1
      | some v =>
          by_cases hap : ∃ f a, v = .app f a
          · obtain ⟨f, a, rfl⟩ := hap
            have hf : f < h := (app_kids hwf hv).1
            rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState I,
              RM.bind_ok (tagOf_appI hI hv)] at hga
            simp only [beq_self_eq_true, ↓reduceIte] at hga
            rw [RM.bind_ok (viewApp_appI hI hv)] at hga
            have hga' : (@getAppArgs RState I fuel f >>= fun as =>
                (pure (as ++ [a]) : AM RState (List Handle))) σ = .ok (as, σ') := hga
            obtain ⟨as', σ₂, h1, h2⟩ := bindOkInv hga'
            obtain ⟨rfl, -⟩ := pureOkInv h2
            have ih := numArgsS_of_getAppArgsI hwf fuel h1 (n + 1)
            rw [numArgsS_app hv hf, ih]
            congr 1
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
            obtain ⟨tg, ht, hne⟩ := tagOf_otherI hI hv hna
            rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState I,
              RM.bind_ok ht] at hga
            simp only [beq_iff_eq, hne, ↓reduceIte] at hga
            have hga' : (pure [] : AM RState (List Handle)) σ = .ok (as, σ') := hga
            obtain ⟨rfl, -⟩ := pureOkInv hga'
            rw [numArgsS_other hv hna]
            simp

end Gen

theorem R04.numArgsS_zero_of_getAppArgsF2' (T : ConLecheX86.F2.Prove.F11.TierI) {σ σ' : RState} {e : Handle}
    {as : List Handle} (hwf : σ.store.WF)
    (hga : @getAppArgs RState T.I coreWalkFuel e σ = .ok (as, σ')) :
    Red.numArgsS σ.store e 0 = some as.length := by
  simpa using numArgsS_of_getAppArgsI T.store_eq hwf coreWalkFuel hga 0

/-- **(2)** The argument count fits in a u32: the arguments sit below `e`, and `e` is live. -/
theorem getAppArgs_len_lt (T : ConLecheX86.F2.Prove.F11.TierI) {σ σ' : RState} {e : Handle}
    {as : List Handle} (hwf : σ.store.WF)
    (hga : @getAppArgs RState T.I coreWalkFuel e σ = .ok (as, σ')) : as.length < 2 ^ 32 := by
  have hk : Red.numArgsS σ.store e 0 = some as.length := R04.numArgsS_zero_of_getAppArgsF2' T hwf hga
  have he : e < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf (liveE_of_numArgsS hk)
  have hle := ConLecheX86.Prove.F11.G4.P2.numArgsS_le (st := σ.store) (e + 1) (Nat.lt_succ_self e) hk
  simp only [Handle] at he hle ⊢
  omega

end ConLecheX86.F2.Prove.F11.Nest.SpineLink146
