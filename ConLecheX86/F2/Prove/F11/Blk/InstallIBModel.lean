import ConLecheX86.F2.Prove.F11.Blk.InstallIBCuts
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
import ConLecheX86.F2.Prove.F11.Tier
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
import ConLecheX86.Prove.F11.Blk.InstallIBModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

/-! ## Two list helpers -/

/-! ## The monad: the three run lemmas and one `mapM` step -/

section Monad

variable {σ : Type}

end Monad

/-! ## The view -/

/-! ## The formers -/

section Formers

variable {σ : Type} [IndCtx σ]

end Formers

/-! ## The constructors (pure) -/

/-! ## The recursors -/

section Recs

variable {σ : Type} [IndCtx σ]

/-- **One `recFire` step at the END of the list.** `blockRecs` recurses head first and conses its record in
front, while the machine appends one record per iteration: this is the lemma that bridges the two. -/
theorem blockRecs_snoc {p : BlockShape} : ∀ (l : List RecShape) (rc : RecShape)
    {s s1 s2 : σ} {rs : List CInfoH} {f : RecRuleFireH},
    @blockRecsF2 σ _ p l s = .ok (rs, s1) → @recFireF2 σ _ p rc s1 = .ok (f, s2) →
    @blockRecsF2 σ _ p (l ++ [rc]) s =
      .ok (rs ++ [.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := f }))], s2)
  | [], rc, s, s1, s2, rs, f, h, hf => by
    obtain ⟨hrs, hs⟩ := ConLecheX86.Prove.F11.Blk.IIns.amPure_ok h
    subst hrs
    rw [hs] at hf
    show @blockRecsF2 σ _ p [rc] s = _
    unfold blockRecsF2
    refine ConLecheX86.Prove.F11.Blk.IIns.amBind_mk hf ?_
    rfl
  | r :: l, rc, s, s1, s2, rs, f, h, hf => by
    unfold blockRecsF2 at h
    obtain ⟨f0, t0, hf0, h2⟩ := ConLecheX86.Prove.F11.Blk.IIns.amBind_ok h
    obtain ⟨rs', t1, hrs0, h3⟩ := ConLecheX86.Prove.F11.Blk.IIns.amBind_ok h2
    have hrs' : @blockRecsF2 σ _ p l t0 = .ok (rs', t1) := hrs0
    obtain ⟨hr1, hr2⟩ := ConLecheX86.Prove.F11.Blk.IIns.amPure_ok h3
    subst hr1
    rw [hr2] at hf
    have ih := blockRecs_snoc l rc hrs' hf

    show @blockRecsF2 σ _ p (r :: (l ++ [rc])) s = _
    unfold blockRecsF2
    refine ConLecheX86.Prove.F11.Blk.IIns.amBind_mk hf0 ?_
    refine ConLecheX86.Prove.F11.Blk.IIns.amBind_mk ih ?_
    rfl

end Recs

end ConLecheX86.F2.Prove.F11.Blk.IIns
