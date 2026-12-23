import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.MinorsFromModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

section Runs

variable [I : IndCtx RState]

variable (hI : ILaw I)
include hI

theorem piTele_ok : ∀ (F : Nat) {h : Handle} {σ σ' : RState} {n b : Nat}, σ.store.WF → LiveE σ.store h →
    (piTele F h : AM RState (Nat × Handle)) σ = .ok ((n, b), σ') → σ' = σ ∧ LiveE σ.store b ∧ n ≤ F
  | 0, h, σ, σ', n, b, _, _, hr => by
    rw [piTele] at hr; cases hr
  | F + 1, h, σ, σ', n, b, hwf, hl, hr => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    by_cases hpi : ∃ t c, v = .forallE t c
    · obtain ⟨t, c, rfl⟩ := hpi
      rw [ConLecheX86.F2.Prove.F11.Iota.RecOf.piTele_pi hI hv] at hr
      obtain ⟨-, ⟨hlc, -⟩⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hv
      cases hc : (piTele F c : AM RState (Nat × Handle)) σ with
      | error e => rw [RM.bind_err hc] at hr; cases hr
      | ok p =>
        obtain ⟨⟨n0, b0⟩, σ0⟩ := p
        rw [RM.bind_ok hc] at hr
        obtain ⟨h1, h2, h3⟩ := piTele_ok F hwf hlc hc
        cases hr
        subst h1
        exact ⟨rfl, h2, by omega⟩
    · have hne : Store.tagOf (.e v) ≠ 7 := by
        intro h; apply hpi; cases v <;> simp [Store.tagOf] at h ⊢
      rw [ConLecheX86.F2.Prove.F11.Iota.RecOf.piTele_other hI hv hne] at hr
      cases hr
      exact ⟨rfl, hl, by omega⟩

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

/-- `isMinorAt` at position `q` (binder `d`): `piTele` answered `(n, b)`, the spine head of `b` is `hd` with node
`v`. -/
theorem isMinorAt_run {pre : List Handle} {mot q : Nat} {σ : RState} {d n b hd : Nat} {v : NodeE}
    (hq : pre[q]? = some d) (hpt : (piTele coreWalkFuel d : AM RState (Nat × Handle)) σ = .ok ((n, b), σ))
    (hwf : σ.store.WF) (hbF : b < 3 * coreWalkFuel) (hfn : Red.appFnS σ.store b = some hd)
    (hv : σ.store.viewE? hd = some v) :
    (isMinorAtF2 pre mot q : AM RState Bool) σ = .ok (ConLecheX86.Prove.F11.Iota.MinorsFrom.minB mot q n v, σ) := by
  have e1 : (exprGetDF2 pre q : AM RState Handle) σ = .ok (d, σ) := by
    unfold exprGetDF2; rw [hq]; rfl
  unfold isMinorAtF2
  rw [RM.bind_ok e1, RM.bind_ok hpt, RM.bind_ok (getAppFn_of_appFnS hI coreWalkFuel hwf hbF hfn)]
  rm_simp [tagOf_run hI hv]
  cases v with
  | bvar m =>
    rw [if_pos (show etag (NodeE.bvar m) = ETag.bvar from rfl), ConLecheX86.Prove.F11.Iota.MinorsFrom.viewBVar_def]
    rm_simp [getStore_run, hI.store, hv]
    unfold ConLecheX86.Prove.F11.Iota.MinorsFrom.minB
    split <;> rfl
  | _ => rfl

end Runs

section Steps

variable [I : IndCtx RState]

theorem minorsFrom_lt {pre : List Handle} {mot q : Nat} (hq : q < pre.length) :
    (minorsFromF2 pre mot q : AM RState (List Nat)) = (do
      let b ← isMinorAtF2 pre mot q
      let rest ← minorsFromF2 pre mot (q + 1)
      if b then pure (q :: rest) else pure rest) := by
  rw [minorsFromF2.eq_def, if_pos hq]

theorem minorsFrom_ge {pre : List Handle} {mot q : Nat} (hq : ¬ q < pre.length) (σ : RState) :
    (minorsFromF2 pre mot q : AM RState (List Nat)) σ = .ok ([], σ) := by
  rw [minorsFromF2.eq_def, if_neg hq]; rfl

def Done (pre : List Handle) (mot : Nat) (σ : RState) (q : Nat) (L : List Nat) : Prop :=
  ∀ v σ', (minorsFromF2 pre mot q : AM RState (List Nat)) σ = .ok (v, σ') →
    (minorsFromF2 pre mot 0 : AM RState (List Nat)) σ = .ok (L ++ v, σ')

theorem Done.zero (pre : List Handle) (mot : Nat) (σ : RState) : Done pre mot σ 0 [] := fun _ _ h => h

theorem Done.step {pre : List Handle} {mot q : Nat} {σ : RState} {L : List Nat} {b : Bool}
    (hq : q < pre.length) (hm : (isMinorAtF2 pre mot q : AM RState Bool) σ = .ok (b, σ))
    (hd : Done pre mot σ q L) : Done pre mot σ (q + 1) (if b then L ++ [q] else L) := by
  intro v σ' hv
  have h := hd (if b then q :: v else v) σ' (by
    rw [minorsFrom_lt hq, RM.bind_ok hm, RM.bind_ok hv]
    cases b <;> rfl)
  rw [h]
  cases b <;> simp

theorem Done.last {pre : List Handle} {mot : Nat} {σ : RState} {L : List Nat}
    (hd : Done pre mot σ pre.length L) : (minorsFromF2 pre mot 0 : AM RState (List Nat)) σ = .ok (L, σ) := by
  have := hd [] σ (minorsFrom_ge (Nat.lt_irrefl _) σ)
  simpa using this

end Steps

end ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
