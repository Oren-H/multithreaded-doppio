import ConLecheX86.F2.Prove.F11.DgenProof
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.F2.Prove.F11.DpinsModel
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfsESpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-- Four word lists (the SHAPE's header, member array, CS words, RS words). -/
abbrev W4 := List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64)

/-- **The SHAPE's words of `GAW`**, chosen. -/
noncomputable def shOf (x : GA) : W4 :=
  Classical.epsilon (fun q : W4 =>
    GShape x.R x.b x.pa x.p x.lv x.block q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ x.membA = shMembers q.1)

theorem shOf_spec {x : GA} (h : GAW x) :
    GShape x.R x.b x.pa x.p x.lv x.block (shOf x).1 (shOf x).2.1 (shOf x).2.2.1 (shOf x).2.2.2 ∧
      x.membA = shMembers (shOf x).1 := by
  obtain ⟨⟨hdr, mw, cw, rw, hS, hm⟩, -⟩ := h
  exact Classical.epsilon_spec (p := fun q : W4 =>
    GShape x.R x.b x.pa x.p x.lv x.block q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ x.membA = shMembers q.1)
    ⟨(hdr, mw, cw, rw), hS, hm⟩

variable (T : TierI)

/-- `ib_target_pins`' ghost at the entry. -/
noncomputable def pAOf (a : IArgs T GA) : Pins.PinsA := ⟨a.a.p, a.a.block, a.a.pa, (shOf a.a).1⟩

/-- `ib_class_stream_recs`' ghost at the entry. -/
noncomputable def sAOf (a : IArgs T GA) : StreamRecs.SRA :=
  ⟨a.a.p, a.a.pa, (shOf a.a).1, (shOf a.a).2.2.2, a.a.b⟩

variable [XHost]

/-! ## Read-only runs of the chunks -/

/-- A run of a chunk is readable when the chunks are. -/
theorem inRO_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  have hcR : RdOK c.1 (8 * c.2.length) := by
    induction R with
    | nil => cases hc
    | cons d R ih =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hR.1
      · exact ih hR.2 hc'
  intro j hj
  have := hcR (8 * o + j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  exact this

/-- **Two runs of the chunks taken read-only beside them** (the chunks are read-only cells: a run's cells are
the chunk's, shared). -/
theorem ro_eq2 {R : RO} {a b : BitVec 64} {ra rb : List (BitVec 64)} (hA : InRO R a ra) (hB : InRO R b rb)
    (Y : SepProp) : (ROCells R ∗ Y) = ((a ↦₆₄ᵣ* ra) ∗ (b ↦₆₄ᵣ* rb) ∗ (ROCells R ∗ Y)) := by
  apply SepProp.Entails.antisymm
  · refine entails_trans (sepConj_mono_left (ro_take hA)) ?_
    refine entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take hB))) ?_
    (simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]) <;> exact entails_refl _
  · refine entails_trans ?_ (sepConj_mono_left (ro_give hA))
    refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give hB)))
    (simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]) <;> exact entails_refl _

/-! ## The laws -/

/-- **`LawsE` at `P0C T nd`** for an argument the entry has, the callees at their ghosts; `xc_pins` given. -/
theorem lawsE_P0C (nd ndP nc : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a)
    (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hxcP : ∃ Z, (P0C T nd).sig.xcells a.a ⊢
      (sigAt (Pins.pinsSig ndP) (pAOf T a)).xcells (pAOf T a) ∗ Z ∗ (P0C T nd).sig.xcells a.a) :
    LawsE T (P0C T nd) a (sigAt (Pins.pinsSig ndP) (pAOf T a)) (pAOf T a)
      (sigAt (StreamRecs.srSig nc) (sAOf T a)) (sAOf T a) := by
  obtain ⟨s0, ⟨-, -, ⟨⟨-, -, -, -, -, -, hIn, hLive⟩, hW⟩, -⟩, -⟩ := ha
  obtain ⟨hS, -⟩ := shOf_spec hW
  obtain ⟨-, ⟨rdw, hrdIn, hrdl, -, hrdms, -, -, -, -, hmsA⟩⟩ := hW
  obtain ⟨hShL, -, hRsL, -, -, -, -, -, -⟩ := hLive
  refine
    { regs := ?_, ps_regs := ?_, ss_regs := ?_, xc_pins := hxcP, xc_srs := ?_, xacc_pins := fun _ => trivial,
      xacc_srs := ?_, hdr := ?_, out_pins := fun _ _ _ => rfl, out_srs := fun _ _ _ _ => rfl,
      view_pins := fun _ => rfl, view_srs := fun _ _ => rfl, need_pins := ?_, need_srs := ?_,
      made_any := fun _ => rfl, made_formers := fun _ => rfl }
  · rintro σ t ⟨⟨h1, h2, h3, h4, h5, h6, -⟩, -⟩
    refine ⟨h1, h3, h4, h5, h6, ?_⟩
    rw [h2]
    show a.a.nested.toNat = if a.a.nested = true then 1 else 0
    cases a.a.nested <;> rfl
  · intro σ t hx hrdi
    refine ⟨⟨hrdi, fun ms hms => ?_⟩, rfl⟩
    exact Leaf.LiveNm.ext hx (hShL.1 ms hms).1.2.1
  · intro σ t hx hrdi
    refine ⟨⟨hrdi, hS.hlen, hS.nr, ⟨hS.rlen, fun j hj => ⟨(hS.recs j hj).name, (hS.recs j hj).type,
      (hS.recs j hj).lps.1⟩⟩, fun rc hrc => ⟨CVLive.ext hx (hRsL rc hrc).1.1,
        Leaf.LiveNm.ext hx (hRsL rc hrc).1.2.1, fun n hn => Leaf.LiveNm.ext hx ((hRsL rc hrc).1.2.2 n hn)⟩,
      hIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, rfl⟩
  · refine ⟨ROCells a.a.R ∗ ROCells32 a.a.R32, ?_⟩
    show (ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells) =
      (((a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗ (shRecs (shOf a.a).1 ↦₆₄ᵣ* (shOf a.a).2.2.2) ∗ a.a.b.cells) ∗
        (ROCells a.a.R ∗ ROCells32 a.a.R32))
    rw [ro_eq2 hS.hdrIn hS.rwIn (ROCells32 a.a.R32 ∗ a.a.b.cells)]
    simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]
  · rintro ⟨hRA, -, hBA⟩
    exact ⟨inRO_rd hRA hS.hdrIn, inRO_rd hRA hS.rwIn, hBA⟩
  · refine ⟨(shOf a.a).1, rdw, ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells, ro_eq2 hS.hdrIn hrdIn _, hS.hlen,
      hS.k, hS.large, hrdl, hrdms, hmsA.symm, fun ⟨hRA, _⟩ => ⟨inRO_rd hRA hS.hdrIn, inRO_rd hRA hrdIn⟩⟩
  · show ndP + 80 + 128 ≤ nd + 128
    omega
  · show nc + 32 + 128 ≤ nd + 128
    omega

end ConLecheX86.F2.Prove.F11.Dgen
