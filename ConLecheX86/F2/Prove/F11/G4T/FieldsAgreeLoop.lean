import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeLoop

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11

section Readers

variable (T : TierI)

theorem tagOf_const {σ : RState} {h n us : Handle} (hv : σ.store.viewE? h = some (.const n us)) :
    @tagOf RState T.I h σ = .ok (.const, σ) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem viewConst_const {σ : RState} {h n us : Handle} (hv : σ.store.viewE? h = some (.const n us)) :
    @viewConst RState T.I h σ = .ok (some (n, us), σ) := by
  simp only [viewConst, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

open ConLecheX86.Prove.F5.Spine (appFnS_app appFnS_other appArgsAccS_app appArgsAccS_other numArgsS_app
  numArgsS_other app_kids node_of_viewE)

theorem tagOf_app {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @tagOf RState T.I h σ = .ok (.app, σ) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

theorem tagOf_other {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : ∃ tg, @tagOf RState T.I h σ = .ok (tg, σ) ∧ tg ≠ .app := by
  cases v with
  | app f a => exact absurd rfl (hna f a)
  | bvar => exact ⟨.bvar, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | fvar => exact ⟨.fvar, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | sort => exact ⟨.sort, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | const => exact ⟨.const, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | lam => exact ⟨.lam, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | forallE => exact ⟨.forallE, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | letE => exact ⟨.letE, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | natLit => exact ⟨.lit, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | strLit => exact ⟨.lit, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩
  | proj => exact ⟨.proj, by simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind], by decide⟩

theorem viewApp_app {σ : RState} {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) :
    @viewApp RState T.I h σ = .ok (some (f, a), σ) := by
  simp only [viewApp, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind]

/-- **The model's head is the machine's** (`spine_len`'s `rdx`): within the fuel, `getAppFn` reads the store only. -/
theorem getAppFn_hit {σ : RState} (hwf : σ.store.WF) : ∀ (fuel : Nat) {h r : Handle}, h < 2 * fuel →
    Red.appFnS σ.store h = some r → @getAppFn RState T.I fuel h σ = .ok (r, σ)
  | 0, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | fuel + 1, h, r, hh, hr => by
    cases hv : σ.store.viewE? h with
    | none => rw [Red.appFnS, hv] at hr; cases hr
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [appFnS_app hv hf] at hr
          have ih := getAppFn_hit hwf fuel (h := f) (by have := app_fn_gap hwf hv; simp only [Handle] at *; omega) hr
          rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
          refine (RM.bind_ok (tagOf_app T hv)).trans ?_
          simp only [beq_self_eq_true, ↓reduceIte]
          refine (RM.bind_ok (viewApp_app T hv)).trans ?_
          exact ih
        · rw [Red.appFnS, hv] at hr; simp [hf] at hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [appFnS_other hv hna] at hr; cases hr
        obtain ⟨tg, ht, hne⟩ := tagOf_other T hv hna
        rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I]
        refine (RM.bind_ok ht).trans ?_
        simp only [beq_iff_eq, hne, ↓reduceIte]
        rfl

end Readers

/-! ## The model: one field of `classFieldsAgree` -/

section FModel

variable (T : TierI)

theorem fvarTypeD_fvar {σ : RState} {h j ty : Handle} (hv : σ.store.viewE? h = some (.fvar j ty)) :
    @fvarTypeD RState T.I h σ = .ok (ty, σ) := by
  simp only [fvarTypeD, tagOf, viewFVarTy, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, beq_self_eq_true, ↓reduceIte]

theorem fvarTypeD_other {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v)
    (hnf : ∀ j ty, v ≠ .fvar j ty) : @fvarTypeD RState T.I h σ = .ok (h, σ) := by
  cases v with
  | fvar j ty => exact absurd rfl (hnf j ty)
  | _ =>
    simp only [fvarTypeD, tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
    rfl

theorem classLeafAt_true {σ : RState} {M : TargetMajor} {lf hd nm us : Handle} (hwf : σ.store.WF)
    (hlf : lf < 2 ^ 32) (hf : Red.appFnS σ.store lf = some hd) (hv : σ.store.viewE? hd = some (.const nm us))
    (hn : nm = M.ind) : @classLeafAt RState T.I M lf σ = .ok (true, σ) := by
  unfold classLeafAt
  rw [RM.bind_ok (getAppFn_hit T hwf coreWalkFuel (by have := hlf; unfold coreWalkFuel; simp only [Handle] at *; omega) hf)]
  rw [RM.bind_ok (tagOf_const T hv)]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [RM.bind_ok (viewConst_const T hv)]
  simp only [hn, beq_self_eq_true]
  rfl

theorem cfa_ord {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {ms : List TargetMajor} {fvs : List Handle} {es : List NestCtorNf} {i : Nat}
    {ks : List ClassField} :
    @classFieldsAgreeF2 RState I mode fe p fts ms fvs es i (.ordinary :: ks) =
      @classFieldsAgreeF2 RState I mode fe p fts ms fvs es (i + 1) ks := by
  conv => lhs; rw [classFieldsAgreeF2]

theorem cfa_rec {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {ms : List TargetMajor} {fvs : List Handle} {es : List NestCtorNf} {i t n : Nat}
    {ks : List ClassField} {σ σ2 : RState} {fv fty lf : Handle} {tB : List Handle} {M : TargetMajor}
    (hfv : fvs[i]? = some fv) (hty : @fvarTypeD RState I fv σ = .ok (fty, σ))
    (hs : @stripPis RState I n fty σ = .ok (some (tB, lf), σ)) (hm : ms[t]? = some M)
    (hl : @classLeafAt RState I M lf σ = .ok (true, σ))
    (hn : @classNodesAgreeF2 RState I mode fe p fts M tB lf fvs i es σ = .ok ((), σ2)) :
    @classFieldsAgreeF2 RState I mode fe p fts ms fvs es i (.recursive t n :: ks) σ =
      @classFieldsAgreeF2 RState I mode fe p fts ms fvs es (i + 1) ks σ2 := by
  conv => lhs; rw [classFieldsAgreeF2]
  rw [ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of (show (@exprGetDF2 RState I fvs i) σ = .ok (fv, σ) by simp only [exprGetDF2, hfv]; rfl)]
  rw [ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of hty, ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of hs]
  dsimp only
  rw [ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of (show (@targetMajorAtF2 RState I ms t) σ = .ok (M, σ) by simp only [targetMajorAtF2, hm]; rfl)]
  rw [ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of hl]
  simp only [↓reduceIte]
  rw [ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of hn]

/-- What the field loop has done after `i` fields: every run of the model on the rest from `σi` is a run of the
whole model from the entry state. -/
def FDone (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (ms : List TargetMajor) (fvs : List Handle) (es : List NestCtorNf) (ks : List ClassField)
    (σ0 : RState) (i : Nat) (σi : RState) : Prop :=
  ∀ σ', @classFieldsAgreeF2 RState I mode fe p fts ms fvs es i (ks.drop i) σi = .ok ((), σ') →
    @classFieldsAgreeF2 RState I mode fe p fts ms fvs es 0 ks σ0 = .ok ((), σ')

theorem FDone.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (fts : List Handle) (ms : List TargetMajor) (fvs : List Handle) (es : List NestCtorNf) (ks : List ClassField)
    (σ0 : RState) : FDone I mode fe p fts ms fvs es ks σ0 0 σ0 := by
  intro σ' h; simpa using h

theorem FDone.ord {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {ms : List TargetMajor} {fvs : List Handle} {es : List NestCtorNf} {ks : List ClassField}
    {σ0 σi : RState} {i : Nat} (hi : i < ks.length) (hk : ks[i] = .ordinary)
    (hd : FDone I mode fe p fts ms fvs es ks σ0 i σi) : FDone I mode fe p fts ms fvs es ks σ0 (i + 1) σi := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, hk, cfa_ord]
  exact h

theorem FDone.rec {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {ms : List TargetMajor} {fvs : List Handle} {es : List NestCtorNf} {ks : List ClassField}
    {σ0 σi σ2 : RState} {i t n : Nat} {fv fty lf : Handle} {tB : List Handle} {M : TargetMajor}
    (hi : i < ks.length) (hk : ks[i] = .recursive t n)
    (hd : FDone I mode fe p fts ms fvs es ks σ0 i σi)
    (hfv : fvs[i]? = some fv) (hty : @fvarTypeD RState I fv σi = .ok (fty, σi))
    (hs : @stripPis RState I n fty σi = .ok (some (tB, lf), σi)) (hm : ms[t]? = some M)
    (hl : @classLeafAt RState I M lf σi = .ok (true, σi))
    (hn : @classNodesAgreeF2 RState I mode fe p fts M tB lf fvs i es σi = .ok ((), σ2)) :
    FDone I mode fe p fts ms fvs es ks σ0 (i + 1) σ2 := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, hk, cfa_rec hfv hty hs hm hl hn]
  exact h

theorem FDone.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {ms : List TargetMajor} {fvs : List Handle} {es : List NestCtorNf} {ks : List ClassField}
    {σ0 σi : RState} (hd : FDone I mode fe p fts ms fvs es ks σ0 ks.length σi) :
    @classFieldsAgreeF2 RState I mode fe p fts ms fvs es 0 ks σ0 = .ok ((), σi) := by
  apply hd
  rw [List.drop_length]
  conv => lhs; rw [classFieldsAgreeF2]
  rfl

end FModel

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

/-! ## The arena's words of an fvar node -/

/-! ## The read-only views are plain -/

variable [XHost]

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
