import ConLecheX86.F2.Prove.F11.DgenAsm
import ConLecheX86.F2.Prove.F11.DgenCtorsLive
import ConLecheX86.F2.Prove.F11.DgenOvlLaw
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.F2.Prove.F11.DpinsModel
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfsESpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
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
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheckText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI)

theorem ib_gen_rec_check_meets_bridge {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_gen_rec_check k) (hT : ConLecheX86.F2.Prove.F11.Dgen.Ovl.OvlCellT T) (nd : Nat)
    (nPi nSr nNf nCc nB nF nI nLp nLz nPb nRt nFe nRu : Nat)
    (hn : (Pins.pinsSig nPi).need ≤ nd ∧ (StreamRecs.srSig nSr).need ≤ nd ∧ 32 ≤ nd ∧
      (G4.P3.ClassesNfs.sig nNf).need ≤ nd ∧ (G4T.ClassesCtors.ccSig nCc).need ≤ nd ∧
      (G4T.FSpec.fySig nB nF nI).need ≤ nd ∧ nLp ≤ nd ∧ nLz ≤ nd ∧ (G4.P6.pbSig nPb).need ≤ nd ∧
      (G4.P5.rtoSig nRt).need ≤ nd ∧ (G4.P3.ClassFeR.sig nFe).need ≤ nd ∧ (G4.P7.rulesOkSig nRu).need ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T nPi).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nSr).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnfs : (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC T nNf).Meets 0 (Kraken.Labels.label! "ib_classes_nfs"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hct : (ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.classesCtorsC T L nCc).Meets 0 (Kraken.Labels.label! "ib_classes_ctors"))
    (hft : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nLp).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nLz).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hpb : (ConLecheX86.F2.Prove.F11.G4.P6.pbC T nPb).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders"))
    (hrt : ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nRt).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (hfe : (ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR.feRC T nFe).Meets 0 (Kraken.Labels.label! "ib_class_fe_r"))
    (hru : ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P7.rulesOkC T mode nRu).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok"))
    (nPop : Nat) (hnPop : nPop ≤ nd)
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN T nPop).Meets 0 (Kraken.Labels.label! "ovl_pop_to")) (hPL : PopLookup T)
    (hLE_part150 : ∀ a, EntOK T (P0C T nd) a →
      (∀ (x : KImg T.V) (σ : RState), KRep T.V a.fe x σ →
        ∃ Q, KCells T.V a.S a.B x = ((a.S + 536#64) ↦₆₄ BitVec.ofNat 64 a.fe.ovl.length) ∗ Q) →
      a.fe.ovl.length < 2 ^ 64 →
      128 + (48 + nPb) ≤ (P0C T nd).sig.need → 128 + (nRt + 144) ≤ (P0C T nd).sig.need →
      128 + (nFe + 48) ≤ (P0C T nd).sig.need → 128 + (nRu + 400) ≤ (P0C T nd).sig.need →
      128 + nPop ≤ (P0C T nd).sig.need →
      REd.LawsEd T (P0C T nd) a ⟨nPb, nRt, nFe, nRu, nPop⟩) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") := by
  obtain ⟨hnP, hnS, -, hnN, hnC, hnFy, hnP', hnZ, hnPb, hnRt, hnFe, hnRu⟩ := hn
  have hk' : XInfixAt ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck.code k := by
    rw [ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck.code_eq_text]; exact hk
  have hPb : 48 + nPb ≤ nd := hnPb
  have hRt : nRt + 144 ≤ nd := hnRt
  have hFe : nFe + 48 ≤ nd := hnFe
  have hRu : nRu + 400 ≤ nd := hnRu
  have hneed : (P0C T nd).sig.need = nd + 128 := rfl
  have hroom : ∀ m, m ≤ nd → 128 + m ≤ (P0C T nd).sig.need := fun m h => by
    rw [hneed, Nat.add_comm 128 m]; exact Nat.add_le_add_right h 128
  have hrep : ∀ a, EntOK T (P0C T nd) a → KRep T.V a.fe a.x a.σ := fun a ha => by
    obtain ⟨_, h, -⟩ := ha
    exact h.2.2.2.1
  exact ib_gen_rec_check_meets_asm T L nd hk' nPi nSr hnP hnS hpins hsr hle hal nB nF nI nLp nLz hnFy hnP' hnZ
    hft hlp hlz nNf nCc hnN hnC (xaC := fun a => L.img a.x.env = a.a.E)
    (xpC := fun a _ _ x' => x'.env = a.x.env) hnfs hct ⟨nPb, nRt, nFe, nRu, nPop⟩ hpb hrt hfe hru hpop hPL
    (fun a hE _ g _ _ x1 _ _ _ _ _ _ _ _ hgx hx1 => by
      show L.img x1.env = a.a.E
      rw [hx1, hgx]; exact hE)
    (fun a => ctors_live_P0C T nd a)
    (fun a ha => hLE_part150 a ha (ConLecheX86.F2.Prove.F11.Dgen.Ovl.ovl_cell_of T hT a) (ConLecheX86.F2.Prove.F11.Dgen.Ovl.ovl_len_of T hT (hrep a ha))
      (hroom _ hPb) (hroom _ hRt) (hroom _ hFe) (hroom _ hRu) (hroom _ hnPop))

end ConLecheX86.F2.Prove.F11.Dgen
