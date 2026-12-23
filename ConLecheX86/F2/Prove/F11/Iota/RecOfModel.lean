import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.Iota.RecOfForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

variable [I : IndCtx RState]

theorem viewBVar_def (h : Handle) : (viewBVar h : AM RState (Option Nat)) =
    (do match (← getStore).viewE? h with | some (.bvar i) => pure (some i) | _ => pure none) := rfl

section Runs

variable (hI : ILaw I)
include hI

theorem getAppFn_of_appFnS : ∀ (F : Nat) {h r : Handle} {σ : RState}, σ.store.WF → h < 3 * F →
    Red.appFnS σ.store h = some r → (getAppFn F h : AM RState Handle) σ = .ok (r, σ)
  | 0, _, _, _, _, hF, _ => by simp at hF
  | F + 1, h, r, σ, hwf, hF, hs => by
    unfold Red.appFnS at hs
    cases hv : σ.store.viewE? h with
    | none => rw [hv] at hs; cases hs
    | some v =>
      rw [hv] at hs
      rw [getAppFn]
      rm_simp [tagOf_run hI hv]
      cases v with
      | app f a =>
        have hk := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hv
        simp only at hk
        obtain ⟨⟨-, hf3⟩, -⟩ := hk
        have hlt : f < h := by simp only [Handle] at hf3 ⊢; omega
        simp only [hlt, ite_true] at hs
        rw [if_pos (show etag (NodeE.app f a) = ETag.app from rfl), viewApp_def]
        rm_simp [getStore_run, hI.store, hv]
        exact getAppFn_of_appFnS F hwf (by simp only [Handle] at hf3 hF ⊢; omega) hs
      | _ => cases hs; rfl

end Runs

/-- The arguments of a spine of a well-formed store are live. -/
theorem appArgsAccS_live : ∀ {st : Store} {h : Handle} {acc args : List Handle}, st.WF2 →
    Red.appArgsAccS st h acc = some args → (∀ x ∈ acc, LiveE st x) → ∀ x ∈ args, LiveE st x := by
  intro st h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args hwf ha hacc
    unfold Red.appArgsAccS at ha
    cases hv : st.viewE? h with
    | none => rw [hv] at ha; cases ha
    | some v =>
      rw [hv] at ha
      cases v with
      | app f a =>
        by_cases hlt : f < h
        · simp only [hlt, ite_true] at ha
          have hk := ConLecheX86.Prove.F11.WalkPureAux.kids hwf.toWF hv
          simp only at hk
          obtain ⟨-, ha', -⟩ := hk
          refine ih f hlt hwf ha ?_
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ha'
          · exact hacc x hx
        · simp [hlt] at ha
      | _ => cases ha; exact hacc

/-! ## `iotaRecOf` cut at the text's calls -/

section Chain

variable (hI : ILaw I)
include hI

theorem iro_none1 {cv : CValH} {mI rP : Nat} {σ0 σ1 : RState}
    (hs1 : (stripPis rP cv.type : AM RState _) σ0 = .ok (none, σ1)) :
    (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ0 = .ok (none, σ1) := by
  simp only [iotaRecOfF2, iotaFrame]
  rm_simp [hs1]

theorem iro_none2 {cv : CValH} {mI rP : Nat} {σ0 σ1 σ2 : RState} {pre : List Handle} {rest : Handle}
    (hs1 : (stripPis rP cv.type : AM RState _) σ0 = .ok (some (pre, rest), σ1)) (hw : mI - rP + 1 < 2 ^ 64)
    (hs2 : (stripPis (mI - rP + 1) rest : AM RState _) σ1 = .ok (none, σ2)) :
    (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ0 = .ok (none, σ2) := by
  have hw' : ¬ 2 ^ 64 ≤ mI - rP + 1 := by omega
  simp only [iotaRecOfF2, iotaFrame, addWord, hw', if_false]
  rm_simp [hs1, hs2]

theorem iro_none3 {cv : CValH} {mI rP : Nat} {σ0 σ1 σ2 : RState} {pre doms : List Handle} {rest body hd : Handle}
    {v : NodeE}
    (hs1 : (stripPis rP cv.type : AM RState _) σ0 = .ok (some (pre, rest), σ1)) (hw : mI - rP + 1 < 2 ^ 64)
    (hs2 : (stripPis (mI - rP + 1) rest : AM RState _) σ1 = .ok (some (doms, body), σ2))
    (hfn : (getAppFn coreWalkFuel body : AM RState Handle) σ2 = .ok (hd, σ2))
    (hv : σ2.store.viewE? hd = some v) (hne : ∀ k, v ≠ .bvar k) :
    (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ0 = .ok (none, σ2) := by
  have hw' : ¬ 2 ^ 64 ≤ mI - rP + 1 := by omega
  simp only [iotaRecOfF2, iotaFrame, addWord, hw', if_false]
  rm_simp [hs1, hs2, hfn, tagOf_run hI hv]
  cases v <;> first | rfl | exact absurd rfl (hne _)

theorem iro_major {cv : CValH} {mI rP : Nat} {σ0 σ1 σ2 : RState} {pre doms : List Handle} {rest body hd : Handle}
    {k : Nat}
    (hs1 : (stripPis rP cv.type : AM RState _) σ0 = .ok (some (pre, rest), σ1)) (hw : mI - rP + 1 < 2 ^ 64)
    (hs2 : (stripPis (mI - rP + 1) rest : AM RState _) σ1 = .ok (some (doms, body), σ2))
    (hfn : (getAppFn coreWalkFuel body : AM RState Handle) σ2 = .ok (hd, σ2))
    (hv : σ2.store.viewE? hd = some (.bvar k)) :
    (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ0 =
      (iotaRecMajorF2 pre doms (mI - rP) rP k : AM RState (Option IotaRec)) σ2 := by
  have hw' : ¬ 2 ^ 64 ≤ mI - rP + 1 := by omega
  simp only [iotaRecOfF2, iotaFrame, addWord, hw', if_false]
  rm_simp [hs1, hs2, hfn, tagOf_run hI hv]
  rw [if_pos (show etag (NodeE.bvar k) = ETag.bvar from rfl), viewBVar_def]
  rm_simp [getStore_run, hI.store, hv]

theorem irm_none {pre doms : List Handle} {nIdx rP k : Nat} {σ2 σ4 : RState} {mins : List Nat} {dom dh : Handle}
    {v : NodeE}
    (hmf : (minorsFromF2 pre (rP + nIdx - k) 0 : AM RState (List Nat)) σ2 = .ok (mins, σ4))
    (hd : doms[nIdx]? = some dom)
    (hfn : (getAppFn coreWalkFuel dom : AM RState Handle) σ4 = .ok (dh, σ4))
    (hv : σ4.store.viewE? dh = some v) (hne : ∀ n us, v ≠ .const n us) :
    (iotaRecMajorF2 pre doms nIdx rP k : AM RState (Option IotaRec)) σ2 = .ok (none, σ4) := by
  simp only [iotaRecMajorF2, exprGetDF2, hd]
  rm_simp [hmf, hfn, tagOf_run hI hv]
  cases v <;> first | rfl | exact absurd rfl (hne _ _)

theorem irm_some {pre doms : List Handle} {nIdx rP k : Nat} {σ2 σ4 : RState} {mins : List Nat} {dom dh n us : Handle}
    {args : List Handle}
    (hmf : (minorsFromF2 pre (rP + nIdx - k) 0 : AM RState (List Nat)) σ2 = .ok (mins, σ4))
    (hd : doms[nIdx]? = some dom)
    (hfn : (getAppFn coreWalkFuel dom : AM RState Handle) σ4 = .ok (dh, σ4))
    (hv : σ4.store.viewE? dh = some (.const n us))
    (hga : (getAppArgs coreWalkFuel dom : AM RState (List Handle)) σ4 = .ok (args, σ4)) :
    (iotaRecMajorF2 pre doms nIdx rP k : AM RState (Option IotaRec)) σ2 =
      ((do let ps ← (args.take (args.length - nIdx)).mapM (exprDropVarsF2 nIdx)
           pure (some (⟨pre, mins, us, ps⟩ : IotaRec))) : AM RState (Option IotaRec)) σ4 := by
  simp only [iotaRecMajorF2, exprGetDF2, hd]
  rm_simp [hmf, hfn, tagOf_run hI hv]
  rw [if_pos (show etag (NodeE.const n us) = ETag.const from rfl), viewConst_def]
  rm_simp [getStore_run, hI.store, hv, hga]

end Chain

end ConLecheX86.F2.Prove.F11.Iota.RecOf
