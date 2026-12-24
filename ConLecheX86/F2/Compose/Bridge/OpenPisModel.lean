import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.M4b.Proof.Facts.Rel
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Prove.F11.G0.OpenModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

theorem tier_stLaws (T : ConLecheX86.F2.Prove.F11.TierI) : @ConLecheX86.Link.Rerun.StLaws RState T.I :=
  letI : IndCtx RState := T.I
  { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
    get_set := fun s => by rw [T.setStore_eq, T.store_eq]
    set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
    store_bump := T.store_bumpGen
    bump_setStore := T.bumpGen_setStore }

/-- **`openPisAtFvarsF` at the tier changes only the store.** -/
theorem op_frame (T : ConLecheX86.F2.Prove.F11.TierI) {n e i : Nat} {s s' : RState} {r : Option (List Handle × Handle)}
    (hrun : @openPisAtFvarsFF2 RState T.I n e i s = .ok (r, s')) : ∃ st, s' = { s with store := st } := by
  letI := T.I
  have h := ConLecheX86.Link.Rerun.openPisAtFvarsF_SOF2 (ConLecheX86.F2.Compose.Bridge.tier_stLaws T) n e i s s' r hrun
  exact ⟨_, h.trans (T.setStore_eq s _)⟩

/-- **`openPisAtFvarsF` at the tier**: on a well-formed store and a live node, a `some` answer is a live node, the
opener made `n` handles, and each is a free-variable node whose type node is live. -/
theorem op_live (T : ConLecheX86.F2.Prove.F11.TierI) {n e i : Nat} {s s' : RState} {fvs : List Handle} {r : Handle}
    (hwf : s.store.WF) (hl : LiveE s.store e)
    (hrun : @openPisAtFvarsFF2 RState T.I n e i s = .ok (some (fvs, r), s')) :
    LiveE s'.store r ∧ fvs.length = n ∧
      ∀ f ∈ fvs, ∃ j ty, s'.store.viewE? f = some (.fvar j ty) ∧ LiveE s'.store ty := by
  letI := T.I
  letI := ConLecheX86.F2.Compose.Bridge.dvLaw T
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  have hst : ∀ x : RState, IndCtx.store x = x.store := T.store_eq
  have hwf' : (IndCtx.store s).WF := by rw [hst]; exact hwf
  have hde : ((IndCtx.store s).decodeE e).isSome := by rw [hst]; exact ConLecheX86.Link.decodeE_isSome_of_view hwf hw
  unfold openPisAtFvarsFF2 at hrun
  obtain ⟨o, s1, h1, h2⟩ := ConLecheX86.Link.Ind.AM.bind_ok hrun
  rcases o with _ | ⟨fvs1, acc1, r1⟩
  · obtain ⟨he, -⟩ := ConLecheX86.Link.Ind.AM.pure_ok h2
    cases he
  obtain ⟨r2, s2, h3, h4⟩ := ConLecheX86.Link.Ind.AM.bind_ok h2
  obtain ⟨he, rfl⟩ := ConLecheX86.Link.Ind.AM.pure_ok h4
  cases he
  obtain ⟨w1, -, hlen, hf, hac, hr⟩ := ConLecheX86.F2.Prove.F11.G0.OpenModel.raw_live n hwf' hde (by intro a ha; simp at ha) h1
  obtain ⟨w2, x2, d2⟩ := ConLecheX86.F2.Prove.F11.G0.OpenModel.il_facts (as := acc1.toList) w1
    (ConLecheX86.Prove.F11.G0.OpenModel.view_of_decode hr) hac (by simpa using h3)
  rw [hst] at x2 hf d2
  rw [hst] at x2
  refine ⟨viewE_of_decodeE d2, hlen, fun f hm => ?_⟩
  obtain ⟨j, ty, hv, hd⟩ := hf f hm
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
  exact ⟨j, ty, x2.viewE? hv, viewE_of_decodeE (by rw [ConLecheX86.Link.decodeE_ext x2 hy]; rfl)⟩

end ConLecheX86.F2.Compose.Bridge
