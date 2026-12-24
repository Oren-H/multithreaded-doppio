import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import X86WP.Mech.Conseq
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
      ctx := fun hk => False.elim hk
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

/-- An intern at the tier, as a step of the store: whatever is open. -/
theorem intern_step (T : ConLecheX86.F2.Prove.F11.TierI) {v : Node} {s s' : RState} {h : Handle}
    (hrun : (@Ind.internF2 RState T.I v) s = .ok (h, s')) :
    ∃ st, s.store.intern2 v = some (h, st) ∧ s' = { s with store := st } := by
  letI := T.I
  letI := dvLaw T
  unfold Ind.internF2 at hrun
  obtain ⟨st, s₁, h1, h2⟩ := ConLecheX86.Link.Ind.AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := ConLecheX86.Link.Ind.getStore_ok_in' h1
  rw [hst1, hs1, T.store_eq] at h2
  revert h2
  cases hi : s.store.intern2 v with
  | none => intro h2; exact absurd h2 (fun hc => ConLecheX86.Link.Ind.AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := ConLecheX86.Link.Ind.AM.bind_ok h2
    have e2 := ConLecheX86.Link.Ind.setStore_ok_in' h3
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.Ind.AM.pure_ok h4
    exact ⟨st', rfl, by rw [e2]; exact T.setStore_eq s st'⟩

/-- `exprDropVars` at the tier keeps a well-formed store well formed, only grows it, and answers a node that decodes:
its steps ask no more than that, so nothing is said of the open variables. -/
theorem dv_decodes (T : ConLecheX86.F2.Prove.F11.TierI) : ∀ (n : Nat) {s s' : RState} {e r : Handle} {eP : ConLeche.Expr},
    s.store.WF → s.store.decodeE e = some eP → @exprDropVarsF2 RState T.I n e s = .ok (r, s') →
    s.store.Ext s'.store ∧ s'.store.WF ∧ (s'.store.decodeE r).isSome
  | 0, s, s', e, r, eP, hwf, he, hrun => by
    letI := T.I
    letI := dvLaw T
    simp only [Ind.exprDropVarsF2] at hrun
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.Ind.AM.pure_ok hrun
    exact ⟨Store.Ext.refl _, hwf, by rw [he]; rfl⟩
  | n + 1, s, s', e, r, eP, hwf, he, hrun => by
    letI := T.I
    letI := dvLaw T
    simp only [Ind.exprDropVarsF2] at hrun
    obtain ⟨z, s₁, k1, z1⟩ := ConLecheX86.Link.Ind.AM.bind_ok hrun
    obtain ⟨st1, i1, rfl⟩ := intern_step T k1
    obtain ⟨w1, x1, n1, -⟩ := ConLecheX86.Link.intern2_spec (v := .l .zero) hwf trivial i1
    have hz : st1.decodeL z = some .zero := by
      rw [ConLecheX86.Link.decodeL_view_lt (ConLecheX86.Link.viewL_of_node n1) (w1.kids_lt n1)]
    obtain ⟨s0, s₂, k2, z2⟩ := ConLecheX86.Link.Ind.AM.bind_ok z1
    obtain ⟨st2, i2, rfl⟩ := intern_step T k2
    obtain ⟨w2, x2, n2, -⟩ := ConLecheX86.Link.intern2_spec (v := .e (.sort z)) w1
      (by simp only [Store.KidsOK, hz, Option.isSome_some]) i2
    have hs0 : st2.decodeE s0 = some (.sort .zero) := by
      rw [ConLecheX86.Link.decodeE_view_lt (ConLecheX86.Link.viewE_of_node n2) (w2.kids_lt n2)]
      simp only [ConLecheX86.Link.decodeL_ext x2 hz, Option.map_some]
    obtain ⟨e', s₃, k3, z3⟩ := ConLecheX86.Link.Ind.AM.bind_ok z2
    unfold instantiate1FastF2 at k3
    obtain ⟨st3, i3, e3⟩ := ConLecheX86.Link.Ind.runStoreW_run_in' k3
    rw [T.setStore_eq] at e3
    subst e3
    rw [T.store_eq] at i3
    obtain ⟨w3, g3, h3⟩ := ConLecheX86.Link.inst1W_specF2 w2 (ConLecheX86.Link.decodeE_ext (x1.trans x2) he) hs0 i3
    obtain ⟨x4, w4, h4⟩ := dv_decodes T n w3 h3 z3
    exact ⟨((x1.trans x2).trans g3.ext).trans x4, w4, h4⟩

/-- **`exprDropVars` at the tier**: on a well-formed store and a live node, the store grew, stays well formed, and
the answer is a live expression node. -/
theorem dv_live (T : ConLecheX86.F2.Prove.F11.TierI) {n : Nat} {s s' : RState} {e r : Handle} (hwf : s.store.WF) (hl : LiveE s.store e)
    (hrun : @exprDropVarsF2 RState T.I n e s = .ok (r, s')) :
    s.store.Ext s'.store ∧ s'.store.WF ∧ LiveE s'.store r := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨eP, heP⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hw)
  obtain ⟨hx, hw', hd⟩ := dv_decodes T n hwf heP hrun
  exact ⟨hx, hw', viewE_of_decodeE hd⟩

variable [XHost]

/-! ## The bridge -/

end ConLecheX86.F2.Compose.Bridge
