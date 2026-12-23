import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import X86WP.Mech.Conseq
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The model on the tier's state -/

/-- **M4b's law at a tier, with an empty invariant**: every clause on the core's entry points holds vacuously;
the one fact used is that the tier's store replacement replaces the store (`TierI.setStore_eq`). -/
@[instance_reducible] def dvLaw (T : ConLecheX86.F2.Prove.F11.TierI) : @ConLecheX86.Link.Ind.IndLaw RState T.I :=
  letI : IndCtx RState := T.I
  @ConLecheX86.Link.Ind.IndLaw.mk RState T.I (fun _ _ _ _ => False)
    { infer := fun _ hk => False.elim hk
      ensureSort := fun _ hk => False.elim hk
      defeq := fun _ hk => False.elim hk
      whnf := fun _ hk => False.elim hk
      isEquivL := fun hk => False.elim hk
      leqL := fun hk => False.elim hk
      ccv := fun _ hk => False.elim hk
      store_set := fun s st => by rw [T.setStore_eq, T.store_eq]
      store_bump := fun s => T.store_bumpGen s
      bump := fun hk => False.elim hk
      wf := fun hk => False.elim hk
      base := fun hk => False.elim hk
      view := fun hk => False.elim hk
      res := fun hk => False.elim hk
      grow := fun hk _ _ => False.elim hk
      kept := fun hk _ _ _ _ => False.elim hk
      recs := fun hk => False.elim hk }

/-- An intern at the tier changes only the store. -/
theorem intern_frame (T : ConLecheX86.F2.Prove.F11.TierI) {v : Node} {s s' : RState} {h : Handle}
    (hrun : (@Ind.internF2 RState T.I v) s = .ok (h, s')) : ∃ st, s' = { s with store := st } := by
  letI := T.I
  letI := dvLaw T
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, h1, h2⟩ := ConLecheX86.Link.Ind.AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := ConLecheX86.Link.Ind.getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).intern2 v with
  | none => intro h2; exact absurd h2 (fun hc => ConLecheX86.Link.Ind.AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := ConLecheX86.Link.Ind.AM.bind_ok h2
    have e2 := ConLecheX86.Link.Ind.setStore_ok_in' h3
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.Ind.AM.pure_ok h4
    exact ⟨st', by rw [e2]; exact T.setStore_eq s st'⟩

/-- **`exprDropVars` at the tier changes only the store.** -/
theorem dv_frame (T : ConLecheX86.F2.Prove.F11.TierI) : ∀ (n : Nat) {s s' : RState} {e r : Handle},
    @exprDropVarsF2 RState T.I n e s = .ok (r, s') → ∃ st, s' = { s with store := st }
  | 0, s, s', e, r, hrun => by
    letI := T.I
    letI := dvLaw T
    simp only [Ind.exprDropVarsF2] at hrun
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.Ind.AM.pure_ok hrun
    exact ⟨_, rfl⟩
  | n + 1, s, s', e, r, hrun => by
    letI := T.I
    letI := dvLaw T
    simp only [Ind.exprDropVarsF2] at hrun
    obtain ⟨z, s₁, k1, z1⟩ := ConLecheX86.Link.Ind.AM.bind_ok hrun
    obtain ⟨st1, rfl⟩ := intern_frame T k1
    obtain ⟨s0, s₂, k2, z2⟩ := ConLecheX86.Link.Ind.AM.bind_ok z1
    obtain ⟨st2, rfl⟩ := intern_frame T k2
    obtain ⟨e', s₃, k3, z3⟩ := ConLecheX86.Link.Ind.AM.bind_ok z2
    unfold instantiate1FastF2 at k3
    obtain ⟨st3, -, e3⟩ := ConLecheX86.Link.Ind.runStoreW_run_in' k3
    rw [T.setStore_eq] at e3
    subst e3
    obtain ⟨st4, rfl⟩ := dv_frame T n z3
    exact ⟨st4, rfl⟩

/-- **`exprDropVars` at the tier**: on a well-formed store and a live node, the store grew, stays well formed, and
the answer is a live expression node. -/
theorem dv_live (T : ConLecheX86.F2.Prove.F11.TierI) {n : Nat} {s s' : RState} {e r : Handle} (hwf : s.store.WF) (hl : LiveE s.store e)
    (hrun : @exprDropVarsF2 RState T.I n e s = .ok (r, s')) :
    s.store.Ext s'.store ∧ s'.store.WF ∧ LiveE s'.store r := by
  letI := T.I
  letI := dvLaw T
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨eP, heP⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hw)
  have hok : ConLecheX86.Link.Ind.StateOK s := ⟨by rw [T.store_eq]; exact hwf⟩
  obtain ⟨hp, hd⟩ := ConLecheX86.Link.Ind.exprDropVars_runF2 n hok (by rw [T.store_eq]; exact heP) hrun
  have hx := hp.ext
  have hw' := hp.ok.wf
  rw [T.store_eq, T.store_eq] at hx
  rw [T.store_eq] at hw' hd
  exact ⟨hx, hw', viewE_of_decodeE (by rw [hd]; rfl)⟩

variable [XHost]

/-! ## The bridge -/

end ConLecheX86.F2.Compose.Bridge
