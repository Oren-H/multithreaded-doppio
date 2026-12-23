import ConLecheX86.F2.Prove.F11.G4.P4MajorsModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4MajorsRes

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-- **A major, read off the model** (member or outside): every ok run of `targetMajorOf` from a well-formed store
has a constant node `M.ind.{M.lvls}` and the live parameters `M.ds` in the entry store. -/
theorem tmo_facts {σ : RState} (hwf : σ.store.WF) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs fvs : List Handle) (mty : Handle) :
    ConLecheX86.Prove.F11.G4.P4.PostS (@targetMajorOfF2 RState T.I mode fe p pfvs fvs mty) σ (fun M => ConLecheX86.Prove.F11.G4.P4.MajFacts σ.store M) := by
  unfold targetMajorOfF2
  refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun args σ1 hA => ?_
  obtain ⟨hσ1, hl⟩ := getAppArgs_inv T hwf _ hA
  subst σ1
  refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun hd σ2 hF => ?_
  have hσ2 := getAppFn_inv T _ hF
  subst σ2
  refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun tg σ3 ht => ?_
  obtain ⟨hσ3, -⟩ := tagOf_inv T ht
  subst σ3
  split
  · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun o σ4 hvc => ?_
    obtain ⟨hσ4, hvo⟩ := viewConst_inv T hvc
    subst σ4
    split
    · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
    · rename_i I us
      have hv := hvo I us rfl
      split
      · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
        refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
        dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ConLecheX86.Prove.F11.G4.P4.PostS.pure' ⟨⟨hd, hv⟩, fun d hd' => hl d (List.mem_of_mem_take (hc.2 ▸ hd'))⟩
        · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
      · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
        split
        · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
        · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
          split
          · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
          · rename_i nPc ctors _
            dsimp only
            split
            · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
            · repeat (first
                | exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
                | exact ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ h => by cases h
                | exact ConLecheX86.Prove.F11.G4.P4.PostS.pure' ⟨⟨hd, hv⟩, fun d hd' => hl d (List.mem_of_mem_take hd')⟩
                | refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
                | ((try dsimp only); split))
  · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'

end ConLecheX86.F2.Prove.F11.G4.P4
