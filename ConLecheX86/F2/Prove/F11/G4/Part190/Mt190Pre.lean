import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part190.Mt190Pre

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part190.Mt190Pre
open_if_ns ConLecheX86.Prove.F11.G4.Part190.Mt190Pre
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4

/-! ## `targetMajorAt`'s answer -/

/-- **The default TMAJ has no domains.** `targetMajorDefault` interns the anonymous name and the pinned empty
level list and then returns a record whose `ds` field is the literal `[]`; whichever handles the two interns
produced, the answer's `ds` is empty. -/
theorem targetMajorDefault_ds (T : TierI) {σ σ' : RState} {M : TargetMajor}
    (hok : @targetMajorDefaultMkF2 RState T.I σ = Except.ok (M, σ')) : M.ds = [] := by
  unfold targetMajorDefaultMkF2 at hok
  obtain ⟨_, s₁, -, h₁⟩ := ConLecheX86.Prove.F11.G4.Part190.Mt190Pre.am_bind_ok hok
  obtain ⟨_, s₂, -, h₂⟩ := ConLecheX86.Prove.F11.G4.Part190.Mt190Pre.am_bind_ok h₁
  obtain ⟨rfl, -⟩ := ConLecheX86.Prove.F11.G4.Part190.Mt190Pre.am_pure_ok h₂
  rfl

/-- **What `ib_tmaj_at`'s model step can return**: either one of the classes it was given, with the store
untouched, or a record with no domains. -/
theorem tmajAt_cases (T : TierI) {ms : List TargetMajor} {c : Nat} {σ σ' : RState} {M : TargetMajor}
    (hok : @targetMajorAtF2 RState T.I ms c σ = Except.ok (M, σ')) :
    (M ∈ ms ∧ σ' = σ) ∨ M.ds = [] := by
  cases hm : ms[c]? with
  | some m =>
      left
      have h : (pure m : AM RState TargetMajor) σ = Except.ok (M, σ') := by
        rw [← hok]; unfold targetMajorAtF2; rw [hm]
      obtain ⟨rfl, hs⟩ := ConLecheX86.Prove.F11.G4.Part190.Mt190Pre.am_pure_ok h
      exact ⟨List.mem_of_getElem? hm, hs⟩
  | none =>
      right
      refine targetMajorDefault_ds T (σ := σ) (σ' := σ') ?_
      rw [← hok]; unfold targetMajorAtF2; rw [hm]

/-! ## The obligation of the entry region -/

theorem dsLive_tmajAt (T : TierI) {ms : List TargetMajor} {c : Nat} {σ σ' σ'' : RState}
    {M : TargetMajor}
    (hok : @targetMajorAtF2 RState T.I ms c σ = Except.ok (M, σ'))
    (hcls : ∀ N ∈ ms, P2.TmLiveD σ.store N)
    (hx : σ.store.Ext σ''.store) :
    ∀ h ∈ M.ds, LiveE σ''.store h := by
  rcases tmajAt_cases T hok with ⟨hmem, -⟩ | hnil
  · exact fun h hh => LiveE.ext hx ((hcls M hmem).2 h hh)
  · intro h hh; simp [hnil] at hh

end ConLecheX86.F2.Prove.F11.G4.Part190.Mt190Pre
