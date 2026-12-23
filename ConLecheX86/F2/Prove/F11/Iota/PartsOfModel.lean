import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-! ## The run cut at the strip -/

/-- The rest of `iotaPartsOfAt` after the field domains: the telescope, the arguments, the indices. -/
noncomputable def kFd (rr : IotaRec) (amt nIdx nF inner : Nat) (fds : List Handle) : RM (Option IIotaParts) := do
  let t ← @piTele RState T.I coreWalkFuel inner
  let args ← @getAppArgs RState T.I coreWalkFuel t.2
  let idx ← @liftIdxArgsF2 RState T.I amt t.1 nF (args.take nIdx)
  pure (some ⟨fds, idx, rr.us, rr.params⟩)

theorem po_none_i {rr : IotaRec} {rP nIdx i : Nat} {rl : RecRuleH} {σ : RState} (hi : ¬ i < rr.minors.length) :
    @iotaPartsOfAtF2 RState T.I rr rP nIdx i rl σ = .ok (none, σ) := by
  unfold iotaPartsOfAtF2
  rw [if_neg hi]
  rfl

theorem exprGetD_in {xs : List Handle} {q : Nat} (hq : q < xs.length) :
    @exprGetDF2 RState T.I xs q = pure xs[q] := by
  unfold exprGetDF2
  rw [List.getElem?_eq_getElem hq]

theorem po_none_strip {rr : IotaRec} {rP nIdx i : Nat} {rl : RecRuleH} {σ : RState} (hi : i < rr.minors.length)
    (hq : rr.minors[i] < rr.pre.length)
    (hs : @stripPis RState T.I rl.nfields (rr.pre[rr.minors[i]]) σ = .ok (none, σ)) :
    @iotaPartsOfAtF2 RState T.I rr rP nIdx i rl σ = .ok (none, σ) := by
  unfold iotaPartsOfAtF2
  rw [if_pos hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, exprGetD_in T hq,
    pure_bind, RM.bind_ok hs]
  rfl

theorem po_some {rr : IotaRec} {rP nIdx i : Nat} {rl : RecRuleH} {σ : RState} (hi : i < rr.minors.length)
    (hq : rr.minors[i] < rr.pre.length) {fd : List Handle} {inner : Handle}
    (hs : @stripPis RState T.I rl.nfields (rr.pre[rr.minors[i]]) σ = .ok (some (fd, inner), σ)) :
    @iotaPartsOfAtF2 RState T.I rr rP nIdx i rl σ =
      (@liftFieldDomsF2 RState T.I (rP - rr.minors[i]) fd 0 >>= fun fds =>
        kFd T rr (rP - rr.minors[i]) nIdx rl.nfields inner fds) σ := by
  unfold iotaPartsOfAtF2
  rw [if_pos hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, exprGetD_in T hq,
    pure_bind, RM.bind_ok hs]
  rfl

/-! ## The loop over the field domains -/

/-- After `j` rounds of `liftFieldDoms amt fd 0` from `σ0`: the lifted domains `out`, the state `σj`. -/
def DoneFd (amt : Nat) (fd : List Handle) (σ0 : RState) (j : Nat) (out : List Handle) (σj : RState) : Prop :=
  ∀ r σ', @liftFieldDomsF2 RState T.I amt (fd.drop j) j σj = .ok (r, σ') →
    @liftFieldDomsF2 RState T.I amt fd 0 σ0 = .ok (out ++ r, σ')

theorem DoneFd.start (amt : Nat) (fd : List Handle) (σ0 : RState) : DoneFd T amt fd σ0 0 [] σ0 := by
  intro r σ' h
  simpa using h

theorem DoneFd.step {amt : Nat} {fd : List Handle} {σ0 σj σ1 : RState} {j : Nat} {out : List Handle} {d' : Handle}
    (hd : DoneFd T amt fd σ0 j out σj) (hj : j < fd.length)
    (hl : @liftLooseBVarsFastF2 RState T.I coreWalkFuel amt j fd[j] σj = .ok (d', σ1)) :
    DoneFd T amt fd σ0 (j + 1) (out ++ [d']) σ1 := by
  intro r σ' h
  have h2 := hd (d' :: r) σ' (by
    rw [List.drop_eq_getElem_cons hj, @liftFieldDomsF2.eq_2 RState T.I]
    rw [RM.bind_ok hl, RM.bind_ok h]
    rfl)
  simpa using h2

theorem DoneFd.fin {amt : Nat} {fd : List Handle} {σ0 σj : RState} {j : Nat} {out : List Handle}
    (hd : DoneFd T amt fd σ0 j out σj) (hj : fd.length ≤ j) :
    @liftFieldDomsF2 RState T.I amt fd 0 σ0 = .ok (out, σj) := by
  have h2 := hd [] σj (by rw [List.drop_eq_nil_of_le hj, @liftFieldDomsF2.eq_1 RState T.I]; rfl)
  simpa using h2

/-! ## The loop over the indices -/

/-! ## The rest -/

theorem kFd_run {rr : IotaRec} {amt nIdx nF inner : Nat} {fds : List Handle} {σ1 σ2 σ3 σ4 : RState}
    {t : Nat × Handle} {args idx : List Handle}
    (hpt : @piTele RState T.I coreWalkFuel inner σ1 = .ok (t, σ2))
    (hga : @getAppArgs RState T.I coreWalkFuel t.2 σ2 = .ok (args, σ3))
    (hli : @liftIdxArgsF2 RState T.I amt t.1 nF (args.take nIdx) σ3 = .ok (idx, σ4)) :
    kFd T rr amt nIdx nF inner fds σ1 = .ok (some ⟨fds, idx, rr.us, rr.params⟩, σ4) := by
  unfold kFd
  rw [RM.bind_ok hpt, RM.bind_ok hga, RM.bind_ok hli]
  rfl

/-! ## The strip -/

open ConLecheX86.Prove.F11.G0.StripModel in
/-- **The strip's facts**: `stripPis` keeps the state; on some, `k` live domains and a live body. -/
theorem strip_facts {σ σ' : RState} (hwf : σ.store.WF) {k : Nat} {h : Handle} (hh : LiveE σ.store h)
    {r : Option (List Handle × Handle)} (hr : @stripPis RState T.I k h σ = .ok (r, σ')) :
    σ' = σ ∧ ∀ tys b, r = some (tys, b) → tys.length = k ∧ LiveE σ.store b ∧ ∀ t ∈ tys, LiveE σ.store t := by
  have hwf' : (@IndCtx.store RState T.I σ).WF := by rw [T.store_eq]; exact hwf
  have hh' : ((@IndCtx.store RState T.I σ).viewE? h).isSome = true := by rw [T.store_eq]; exact hh
  have e := @ConLecheX86.Prove.F11.G0.StripModel.stripPis_ok RState T.I σ hwf' k h hh'
  rw [hr] at e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨rfl, fun tys b hp => ?_⟩
  rw [T.store_eq] at hp
  exact ConLecheX86.Prove.F11.Iota.PartsOf.stripP_facts hwf k hh hp

/-! ## The spine -/

open ConLecheX86.Prove.F5.Spine (appFnS_app appFnS_other appArgsAccS_app appArgsAccS_other numArgsS_app
  numArgsS_other app_kids)

/-- **`spine_len`'s model on a live node** (`spineLenK`'s: `getAppFn`, then `getAppArgs`): the arguments `args`
M3a's `appArgsAccS` answers, the count `numArgsS`, the state kept. -/
theorem spine_run {σ : RState} (hwf2 : σ.store.WF2) {e : Handle} (hl : LiveE σ.store e) :
    ∃ args hd, Red.appArgsAccS σ.store e [] = some args ∧ Red.numArgsS σ.store e 0 = some args.length ∧
      @getAppArgs RState T.I coreWalkFuel e σ = .ok (args, σ) ∧
      (do
        let h ← @getAppFn RState T.I coreWalkFuel e
        let as ← @getAppArgs RState T.I coreWalkFuel e
        pure (as.length, h) : RM (Nat × Handle)) σ = .ok ((args.length, hd), σ) := by
  have hwf : σ.store.WF := hwf2.toWF
  have he := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hl
  obtain ⟨⟨k, hk⟩, ⟨args, hA⟩, ⟨hd, hh⟩⟩ := ConLecheX86.Prove.F11.Iota.PartsOf.spine_some hwf (e + 1) (Nat.lt_succ_self e) hl 0 []
  obtain ⟨h1, h2, h3⟩ := ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.spine_model T hwf he hk hh hA
  refine ⟨args, hd, hA, by rw [hk, h3], h1, ?_⟩
  rw [RM.bind_ok h2, RM.bind_ok h1]
  rfl

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
