import ConLecheX86.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Cap16 (denoteAgree)

namespace ConLecheX86.F2.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopValue (rhoAfter)
open ConLecheX86.F2.Prove.Cap16.TopValue (rho_keep renOK_step)

variable [X86WP.XHost]

/-- A ghost with another store and renaming. -/
def ghRun {V : Tables2} (gh : Ghost V) (st' : Store) (ρ' : Handle → Handle) : Ghost V :=
  { gh with st := st', rho := ρ' }

/-- A handle a step may rely on: `RenOK`, and live in the read store at or above the base. -/
def Ready {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (u : Handle) : Prop :=
  RenOK x gh u ∧ (x.sb ≤ u → (x.st.node? u).isSome)

theorem pw_ext {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    ConLecheX86.Model.Store.Ext st st' := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact ConLecheX86.Model.Store.Ext.refl st
  · exact (hw.2 (Nat.le_of_not_lt hl)).ext

theorem pw_wf {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') (hwf : st.WF) :
    st'.WF := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact hwf
  · exact (hw.2 (Nat.le_of_not_lt hl)).wf.toWF

theorem ren_list {V : Tables2} {x : PromoArgs2 V} (hwf0 : x.st.WF2) :
    ∀ {st st' : Store} {L L' : List Handle}, PromotedList x.sb x.st st st' L L' →
    ∀ (gh : Ghost V), gh.st = st → gh.st.WF → (∀ h ∈ L, x.sb ≤ h → (x.st.node? h).isSome) →
    ∀ (S : Handle → Prop), (∀ u, S u → Ready x gh u) →
      st'.WF ∧ ConLecheX86.Model.Store.Ext gh.st st' ∧
      (∀ u, S u → rhoList gh.rho L L' u = gh.rho u) ∧
      (∀ u, S u ∨ u ∈ L → RenOK x (ghRun gh st' (rhoList gh.rho L L')) u) ∧
      (∀ i (hi : i < L.length) (hi' : i < L'.length), rhoList gh.rho L L' L[i] = L'[i]) := by
  intro st st' L L' hl
  induction hl with
  | nil =>
    intro gh hst hwf _ S hS
    subst hst
    refine ⟨hwf, ConLecheX86.Model.Store.Ext.refl _, fun u _ => by rw [rhoList_nil], fun u hu => ?_,
      fun i hi _ => absurd hi (by simp)⟩
    rcases hu with hu | hu
    · have h1 := (hS u hu).1
      show (x.sb ≤ u → rhoList gh.rho [] [] u < gh.st.top ∧ denoteAgree x.st gh.st u (rhoList gh.rho [] [] u)) ∧
        (u < x.sb → rhoList gh.rho [] [] u = u)
      rw [rhoList_nil]; exact h1
    · simp at hu
  | @cons st0 st1 st2 h h' hs hs' hw hl ih =>
    intro gh hst hwf hlv S hS
    subst hst
    have hext1 : ConLecheX86.Model.Store.Ext gh.st st1 := pw_ext hw
    have hwf1 : st1.WF := pw_wf hw hwf
    have hlh : x.sb ≤ h → (x.st.node? h).isSome := hlv h (List.mem_cons_self ..)
    have hkeep : ∀ u, RenOK x gh u → rhoAfter gh.rho h h' u = gh.rho u :=
      fun u hu => rho_keep hwf0 hlh hw hu
    have e : rhoAfter gh.rho h h' h = h' := by simp [rhoAfter]
    have hnew : RenOK x (ghRun gh st1 (rhoAfter gh.rho h h')) h := by
      refine ⟨fun hge => ?_, fun hlt => ?_⟩
      · have hp := hw.2 hge
        show rhoAfter gh.rho h h' h < st1.top ∧ denoteAgree x.st st1 h (rhoAfter gh.rho h h' h)
        rw [e]; exact ⟨hp.live, hp.agree⟩
      · show rhoAfter gh.rho h h' h = h
        rw [e]; exact (hw.1 hlt).1
    have hS1 : ∀ u, (S u ∨ u = h) → Ready x (ghRun gh st1 (rhoAfter gh.rho h h')) u := by
      intro u hu
      rcases hu with hu | rfl
      · obtain ⟨hr, hl'⟩ := hS u hu
        exact ⟨renOK_step hwf0 hwf hext1 hl' (hkeep u hr) hr, hl'⟩
      · exact ⟨hnew, hlh⟩
    obtain ⟨w2, e2, k2, r2, i2⟩ := ih (ghRun gh st1 (rhoAfter gh.rho h h')) rfl hwf1
      (fun u hu hge => hlv u (List.mem_cons_of_mem _ hu) hge) (fun u => S u ∨ u = h) hS1
    refine ⟨w2, hext1.trans e2, fun u hu => ?_, fun u hu => ?_, fun i hi hi' => ?_⟩
    · have k2' : rhoList (rhoAfter gh.rho h h') hs hs' u = rhoAfter gh.rho h h' u := k2 u (Or.inl hu)
      rw [rhoList_cons, k2']; exact hkeep u (hS u hu).1
    · have r2' : ∀ u, (S u ∨ u = h) ∨ u ∈ hs →
          RenOK x (ghRun gh st2 (rhoList (rhoAfter gh.rho h h') hs hs')) u := r2
      rw [rhoList_cons]
      rcases hu with hu | hu
      · exact r2' u (Or.inl (Or.inl hu))
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact r2' u (Or.inl (Or.inr rfl))
        · exact r2' u (Or.inr hu)
    · cases i with
      | zero =>
        have k2' : rhoList (rhoAfter gh.rho h h') hs hs' h = rhoAfter gh.rho h h' h := k2 h (Or.inr rfl)
        show rhoList (rhoAfter gh.rho h h') hs hs' h = h'
        rw [k2', e]
      | succ i =>
        have i2' : ∀ i (hi : i < hs.length) (hi' : i < hs'.length),
            rhoList (rhoAfter gh.rho h h') hs hs' hs[i] = hs'[i] := i2
        exact i2' i (by simpa using hi) (by simpa using hi')

end ConLecheX86.F2.Prove.Cap16.TopCrec
