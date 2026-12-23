import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.F2.Prove.F11.Blk.InstallIBModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.Prove.F11.Blk.InstallIBBumpRecs

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

section Bump

variable {σ : Type} [IndCtx σ]

/-! ### The combinators of `SK` (four: no `setStore`) -/

/-! ### The read leaves under `SK` (no store law is used) -/

/-! ### The combinators of `GB` (five, as `SO` has) -/

variable (L : StLaws σ)
include L

/-- `intern` writes, so it has `GB` and NOT `SK`. -/
theorem intern_GB (v : Node) : ConLecheX86.Prove.F11.Blk.IIns.GB (Ind.internF2 (σ := σ) v) := by
  unfold Ind.internF2
  refine ConLecheX86.Prove.F11.Blk.IIns.GB.getStore L (fun st => ?_)
  split
  · exact ConLecheX86.Prove.F11.Blk.IIns.GB.setStore L _ (ConLecheX86.Prove.F11.Blk.IIns.GB.pure L _)
  · exact ConLecheX86.Prove.F11.Blk.IIns.GB.fail L _

theorem exprDropVars_GB : ∀ (n : Nat) (e : Handle), ConLecheX86.Prove.F11.Blk.IIns.GB (exprDropVarsF2 (σ := σ) n e) := by
  intro n
  induction n with
  | zero => intro e; rw [exprDropVarsF2]; exact ConLecheX86.Prove.F11.Blk.IIns.GB.pure L _
  | succ n ih =>
    intro e
    rw [exprDropVarsF2]
    refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (intern_GB L _) (fun z => ?_)
    refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (intern_GB L _) (fun s0 => ?_)
    refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.runStoreW_GB L _) (fun e' => ?_)
    exact ih e'

theorem recFire_GB (p : Ind.BlockShape) (rc : Ind.RecShape) :
    ConLecheX86.Prove.F11.Blk.IIns.GB (Ind.recFireF2 (σ := σ) p rc) := by
  unfold Ind.recFireF2
  split
  · exact ConLecheX86.Prove.F11.Blk.IIns.GB.pure L _
  refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.stripPis_GB L _ _) (fun o => ?_)
  rcases o with _ | q
  · exact ConLecheX86.Prove.F11.Blk.IIns.GB.pure L _
  refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.tagOf_GB L _) (fun t => ?_)
  split
  · refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.viewBind_GB L _) (fun o2 => ?_)
    rcases o2 with _ | ⟨dom, b⟩
    · exact ConLecheX86.Prove.F11.Blk.IIns.GB.failDanglingE L
    refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.getAppFn_GB L _ _) (fun hd => ?_)
    refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.tagOf_GB L _) (fun t2 => ?_)
    split
    · refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.viewConst_GB L _) (fun o3 => ?_)
      rcases o3 with _ | ⟨n, us⟩
      · exact ConLecheX86.Prove.F11.Blk.IIns.GB.failDanglingE L
      refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.viewLs_GB L _) (fun lvls => ?_)
      refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.getAppArgs_GB L _ _) (fun args => ?_)
      refine ConLecheX86.Prove.F11.Blk.IIns.GB.bind L (ConLecheX86.Prove.F11.Blk.IIns.mapM_GB L _ (fun x => exprDropVars_GB L _ x) _) (fun ps => ?_)
      exact ConLecheX86.Prove.F11.Blk.IIns.GB.pure L _
    · exact ConLecheX86.Prove.F11.Blk.IIns.GB.pure L _
  · exact ConLecheX86.Prove.F11.Blk.IIns.GB.pure L _

end Bump

theorem tierStLaws (T : TierI) : @ConLecheX86.Link.Rerun.StLaws RState T.I :=
  letI : IndCtx RState := T.I
  { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
    get_set := fun s => by rw [T.setStore_eq, T.store_eq]
    set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
    store_bump := T.store_bumpGen
    bump_setStore := T.bumpGen_setStore }

end ConLecheX86.F2.Prove.F11.Blk.IIns
