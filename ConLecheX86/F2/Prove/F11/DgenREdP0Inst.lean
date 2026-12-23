import ConLecheX86.F2.Prove.F11.DgenREdHelp
import ConLecheX86.F2.Prove.F11.DgenMade
import ConLecheX86.F2.Prove.F11.DgenLaws110
import ConLecheX86.F2.Prove.F11.DgenREdP0
import ConLecheX86.F2.Prove.F11.DgenREdP1
import ConLecheX86.F2.Prove.F11.DgenREdOR
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.DgenREdP0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.Prove.F11.Dgen ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)

variable [XHost] (T : TierI)

/-! ## The instance -/

set_option maxRecDepth 8000 in
/-- **`LawsEd` at `P0C T nd`** for an argument the region has (`EntOK`), with the callees' stack needs `nds`
inside the signature's `need`. -/
noncomputable def lawsEd_P0C (nd : Nat) (nds : Nds) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a)
    (hpb : 48 + nds.pb ≤ nd) (hrto : nds.rto + 144 ≤ nd) (hfe : nds.fe + 48 ≤ nd)
    (hru : nds.ru + 400 ≤ nd) (hpop : nds.pop ≤ nd)
    (hovlC : ∀ (x : KImg T.V) (σ : RState), KRep T.V a.fe x σ →
      ∃ Q, KCells T.V a.S a.B x = ((a.S + 536#64) ↦₆₄ BitVec.ofNat 64 a.fe.ovl.length) ∗ Q)
    (hovlA : ∀ x : KImg T.V, KAcc T.V a.S a.B x → RdOK (a.S + 536#64) 8)
    (hovlL : a.fe.ovl.length < 2 ^ 64) :
    LawsEd T (P0C T nd) a nds := by
  obtain ⟨hIn, hL, hacc, hW⟩ := entry_facts T ha
  have hS := shape_of T ha
  refine
    { hdr := (shOf a.a).1
      rs := (shOf a.a).2.2.2
      b := a.a.b
      R := a.a.R
      SA := (xPick T nd a ha).1.1
      RC := (xPick T nd a ha).1.2.1
      Ps := (xPick T nd a ha).1.2.2.1
      X := ROCells32 a.a.R32 ∗ (xPick T nd a ha).1.2.2.2
      xcells_open := entails_trans (xPick T nd a ha).2.1 (Entails.of_eq (by ac_rfl))
      xcells_close := fun g z _ =>
        entails_trans (Entails.of_eq (by ac_rfl))
          (close_with_mr _ _ _ _ _ _ _ _ _ (xPick T nd a ha).2.2.1 (edMRDom_C T a g z))
      xacc := xacc_C T nd a ha
      hdr_len := hS.hlen
      shnp := hS.np
      nparams := hIn.2.2.2.2.1
      fits := (xPick T nd a ha).2.2.2.1
      ncls32 := hIn.2.2.2.2.2.2.2.1
      npre32 := hIn.2.2.2.2.2.2.2.2.1
      hPbSzCls := hIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      btop := hIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      nidx32 := hIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      shk := hS.k
      shnr := hS.nr
      rscv := rscv_of hS.rlen hS.recs
      rstgt := rstgt_of hS.rlen hS.recs
      rsmirp := rsmirp_of hS.rlen hS.recs
      c3 := hIn.2.2.2.2.2.2.2.2.2.2.2.1
      c1 := hIn.2.2.2.2.2.2.2.2.2.2.2.2.1
      recs_live := fun rc hrc => (hL.2.2.1 rc hrc).1
      ms_live := by
        intro M hM
        refine ⟨hL.2.2.2.2.2.2.2.1 M hM, ?_⟩
        obtain ⟨c, hc, heq⟩ := List.getElem_of_mem hM
        obtain ⟨rw, hG⟩ := hIn.2.1
        obtain ⟨tm, _cw, _nw, hT⟩ := hG.2.2.2.2.2.2 c hc
        have hn := hT.2.1.nctors
        simp only [TmNCtors] at hn
        subst heq
        exact hn ▸ (lo32 tm 7).isLt
      tbl_live := hL.2.2.2.2.2.2.1
      lps_in := fun j hj => lpsIn_cons ((hS.recs j hj).lps.2)
      MO := edOwned T a
      MR := edROPart T a
      MV := edLent T a
      made_in := fun g _ => made_in_C T nd a ha g
      mo_lends := fun g z hg => DgenREd.mo_lends_C T a g z hg
      mr_ro := fun g z _ => mr_ro_C T a g z
      m_views := fun g z _ => m_views_C T a g z
      pb_len := fun _ _ _ _ _ _ h => gm_prefix_length h
      rto_lps := fun gg σ σ' cvGs _ _ h => rto_lps_of T.I a.a.mode a.fe gg a.a.p.k a.a.p.recs
        (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ σ' cvGs h
      ovl_cell := hovlC
      ovl_acc := hovlA
      ovl_len := hovlL
      need_pb := by show 128 + (48 + nds.pb) ≤ nd + 128; omega
      need_rto := by show 128 + (nds.rto + 144) ≤ nd + 128; omega
      need_fe := by show 128 + (nds.fe + 48) ≤ nd + 128; omega
      need_ru := by show 128 + (nds.ru + 400) ≤ nd + 128; omega
      need_pop := by show 128 + nds.pop ≤ nd + 128; omega
      view_ret := fun _ => rfl
      res_ret := fun _ _ _ h => h
      out_ret := DgenREdOR.edO_out_ret_C T nd nds a (shOf a.a).2.2.2
        hIn.2.2.2.2.2.2.2.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2.2.2.2.2.1
        (fun j hj => (hS.recs j hj).lps.2) (DgenREdOR.nfsTm_C T a) (DgenREdOR.oh_outRhs nds.ru) }

end ConLecheX86.F2.Prove.F11.DgenREdP0
