import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import X86WP.Mech.Conseq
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
import ConLecheX86.Compose.Bridge.OpenPisModel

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
  obtain ⟨eP, heP⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hw)
  have hok : ConLecheX86.Link.Ind.StateOK s := ⟨by rw [T.store_eq]; exact hwf⟩
  obtain ⟨-, hd⟩ := ConLecheX86.Link.Ind.Facts.openPisAtFvarsF_runF2 hok (by rw [T.store_eq]; exact heP) hrun
  rw [T.store_eq] at hd
  obtain ⟨xs, x, hop, h1, h2⟩ := ConLecheX86.Link.Ind.Facts.denoteOpen_some_inv hd
  obtain ⟨hlen, hfv⟩ := ConLecheX86.Compose.Bridge.cl_openPisAtFvars_fvars n hop
  obtain ⟨hlen', hmem⟩ := ConLecheX86.Compose.Bridge.mapM_option_some h1
  refine ⟨viewE_of_decodeE (by rw [h2]; rfl), hlen'.trans hlen, fun f hf => ?_⟩
  obtain ⟨y, hy, hdy⟩ := hmem f hf
  obtain ⟨j, tyP, rfl⟩ := hfv y hy
  obtain ⟨ty, hv, -, hdt⟩ := ConLecheX86.Link.decodeE_fvar_inv hdy
  exact ⟨j, ty, hv, viewE_of_decodeE (by rw [hdt]; rfl)⟩

end ConLecheX86.F2.Compose.Bridge
