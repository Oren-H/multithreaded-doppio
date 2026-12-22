import ConLecheX86.F2.Prove.F11.DgenREntryP0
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
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_append)

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## A copy beside the records -/

/-- `X` holds a copy of `V` beside itself, with something left over. -/
def Copy (X V : SepProp) : Prop := X ⊢ V ∗ anyHeap ∗ X

theorem to_any (P : SepProp) : P ⊢ P ∗ anyHeap := by
  have h : P ⊢ P ∗ emp := by rw [sepConj_emp]; exact entails_refl _
  exact entails_trans h (sepConj_mono_right (entails_anyHeap _))

theorem Copy.nil (X : SepProp) : Copy X SepProp.emp := by
  unfold Copy
  rw [emp_sepConj]
  have h : X ⊢ emp ∗ X := by rw [emp_sepConj]; exact entails_refl _
  exact entails_trans h (sepConj_mono_left (entails_anyHeap _))

theorem Copy.star {X V1 V2 : SepProp} (h1 : Copy X V1) (h2 : Copy X V2) : Copy X (V1 ∗ V2) := by
  unfold Copy at *
  refine entails_trans h1 ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right h2)) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_anyHeap anyHeap)))
  (simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]) <;> exact entails_refl _

theorem Copy.weaken {X V V' : SepProp} (h : Copy X V) (hV : V ⊢ V' ∗ anyHeap) : Copy X V' := by
  unfold Copy at *
  refine entails_trans h ?_
  refine entails_trans (sepConj_mono_left hV) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_anyHeap anyHeap)))
  (simp only [sepConj_assoc]) <;> exact entails_refl _

theorem Copy.pure {X V : SepProp} {φ : Prop} (hφ : φ) (h : Copy X V) : Copy X (⌜φ⌝ ∗ V) :=
  h.weaken (entails_trans (pure_intro hφ) (to_any _))

theorem Copy.ex {α : Sort _} {X : SepProp} {V : α → SepProp} (x : α) (h : Copy X (V x)) :
    Copy X (∃∗ y, V y) :=
  h.weaken (entails_trans (sepExists_intro x) (to_any _))

theorem Copy.ro {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (Y : SepProp) (h : InRO R a rec) :
    Copy (ROCells R ∗ Y) (a ↦₆₄ᵣ* rec) := by
  unfold Copy
  refine entails_trans (sepConj_mono_left (ro_take h)) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (entails_anyHeap SepProp.emp)))
  rw [emp_sepConj]
  (simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]) <;> exact entails_refl _

theorem Copy.cells (A B : SepProp) (b : Blk) : Copy (A ∗ B ∗ b.cells) b.cells := by
  unfold Copy
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (wordsRO_dup b.bb b.bw))) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (entails_anyHeap SepProp.emp)))
  rw [emp_sepConj]
  (simp only [Blk.cells, sepConj_assoc, sepConj_comm, sepConj_left_comm]) <;> exact entails_refl _

/-! ## A run of words as u32 cells -/

theorem sw_lo (w : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    (w.setWidth 32).extractLsb' k 8 = w.extractLsb' k 8 := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  have : k + i < 32 := by omega
  simp [this]

theorem sw_hi (w : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    ((w >>> 32).setWidth 32).extractLsb' k 8 = w.extractLsb' (32 + k) 8 := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have : k + i < 32 := by omega
  simp only [this, decide_true, Bool.true_and]
  congr 1; omega

/-- A read-only word is its two u32 halves, low half first. -/
theorem w64RO_split32 (a w : BitVec 64) :
    (a ↦₆₄ᵣ w) = ((a ↦₃₂ᵣ w.setWidth 32) ∗ ((a + 4#64) ↦₃₂ᵣ (w >>> 32).setWidth 32)) := by
  simp only [pointsTo64RO, pointsTo32RO, sepConj_assoc]
  rw [sw_lo w 0 (by omega), sw_lo w 8 (by omega), sw_lo w 16 (by omega), sw_lo w 24 (by omega),
    sw_hi w 0 (by omega), sw_hi w 8 (by omega), sw_hi w 16 (by omega), sw_hi w 24 (by omega)]
  have e0 : a + 4#64 + 0#64 = a + 4#64 := by bv_omega
  have e1 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have e2 : a + 4#64 + 2#64 = a + 6#64 := by bv_omega
  have e3 : a + 4#64 + 3#64 = a + 7#64 := by bv_omega
  rw [e0, e1, e2, e3]

/-- The u32 halves of a word list, low half first. -/
def halves : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.setWidth 32 :: (w >>> 32).setWidth 32 :: halves ws

theorem halves_length (ws : List (BitVec 64)) : (halves ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [halves, List.length_cons, ih]; omega

theorem halves_getElem (ws : List (BitVec 64)) (i : Nat) (hi : i < (halves ws).length) :
    (halves ws)[i] = u32At ws i := by
  induction ws generalizing i with
  | nil => simp [halves] at hi
  | cons w ws ih =>
    match i, hi with
    | 0, _ => simp [halves, u32At]
    | 1, _ => simp [halves, u32At]
    | j + 2, hj =>
      have hj' : j < (halves ws).length := by simp only [halves, List.length_cons] at hj; omega
      simp only [halves, List.getElem_cons_succ]
      rw [ih j hj']
      unfold u32At
      have e1 : (j + 2) % 2 = j % 2 := by omega
      have e2 : (j + 2) / 2 = j / 2 + 1 := by omega
      simp only [e1, e2, lo32, hi32, List.getD_cons_succ]

theorem w64s_w32s (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄ᵣ* ws) = (a ↦₃₂ᵣ* halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    show ((a ↦₆₄ᵣ w) ∗ ((a + 8#64) ↦₆₄ᵣ* ws)) =
      ((a ↦₃₂ᵣ w.setWidth 32) ∗ ((a + 4#64) ↦₃₂ᵣ (w >>> 32).setWidth 32) ∗
        ((a + 4#64 + 4#64) ↦₃₂ᵣ* halves ws))
    rw [w64RO_split32, ih, sepConj_assoc, show a + 4#64 + 4#64 = a + 8#64 by bv_omega]

variable [XHost]

/-- **A counted level-parameter list in a run of words** gives its read-only u32 view (`LpsRO`), the rest of the
run left over. -/
theorem lpsRO_of_words (L : BitVec 64) (lps : List Handle) (lw : List (BitVec 64)) (h : LpsAt lps lw)
    (hrd : RdOK L (8 * lw.length)) : (L ↦₆₄ᵣ* lw) ⊢ LpsRO L lps ∗ anyHeap := by
  obtain ⟨hl, h0, hj⟩ := h
  rw [w64s_w32s]
  have hH : (halves lw).length = 2 * lw.length := halves_length lw
  have hn : lps.length + 1 ≤ (halves lw).length := by omega
  rw [← List.take_append_drop (lps.length + 1) (halves lw), words32RO_append]
  refine sepConj_mono ?_ (entails_anyHeap _)
  have hget : ∀ i (hi : i < (halves lw).length), (halves lw)[i] = u32At lw i := halves_getElem lw
  generalize halves lw = H at hH hn hget ⊢
  match H, hH, hn, hget with
  | [], _, hn, _ => exact absurd hn (by simp)
  | x :: H', hH, hn, hget =>
    rw [List.take_succ_cons]
    have hx : x = BitVec.ofNat 32 lps.length := by
      have e := hget 0 (by simp)
      simp only [List.getElem_cons_zero] at e
      rw [e]
      apply BitVec.eq_of_toNat_eq
      rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      rw [← h0]; exact (u32At lw 0).isLt
    subst hx
    unfold LpsRO
    refine entails_trans ?_ (sepExists_intro (H'.take lps.length))
    refine pure_intro ⟨?_, ?_, ?_⟩
    · apply List.ext_getElem
      · simp only [List.length_map, List.length_take]; simp only [List.length_cons] at hn; omega
      · intro j h1 h2
        simp only [List.getElem_map, List.getElem_take]
        have e := hget (j + 1) (by
          simp only [List.length_cons, List.length_take, List.length_map] at h1 ⊢; omega)
        simp only [List.getElem_cons_succ] at e
        rw [e]; exact hj j h2
    · rw [← h0]; exact (u32At lw 0).isLt
    · exact hrd.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)

theorem Copy.lps {R : RO} {L : BitVec 64} {lps : List Handle} (Y : SepProp) (hR : ROAcc R)
    (h : LpsIn R L lps) : Copy (ROCells R ∗ Y) (LpsRO L lps) := by
  obtain ⟨lw, hin, hat⟩ := h
  exact (Copy.ro Y hin).weaken (lpsRO_of_words L lps lw hat (inRO_rd hR hin))

/-- The recursors' LPS lists (`Pins.rsLpsRO`), one per RS entry, from the chunks. -/
theorem Copy.rsLps {R : RO} (Y : SepProp) (hR : ROAcc R) (rcs : List RecShape) :
    ∀ (rw : List (BitVec 64)), rw.length = 6 * rcs.length →
      (∀ j (hj : j < rcs.length), LpsIn R (rw.getD (6 * j + 3) 0#64) (rcs[j]).cvR.lps) →
      Copy (ROCells R ∗ Y) (Pins.rsLpsRO rw rcs) := by
  induction rcs with
  | nil =>
    intro rw hl _
    have : rw = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    exact Copy.nil _
  | cons rc rcs ih =>
    intro rw hl hL
    match rw, hl with
    | [], hl | [_], hl | [_, _], hl | [_, _, _], hl | [_, _, _, _], hl | [_, _, _, _, _], hl =>
      simp only [List.length_cons, List.length_nil] at hl; omega
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: rw', hl =>
      have hl' : rw'.length = 6 * rcs.length := by simp only [List.length_cons] at hl; omega
      show Copy _ (LpsRO w3 rc.cvR.lps ∗ Pins.rsLpsRO rw' rcs)
      refine Copy.star (Copy.lps Y hR ?_) (ih rw' hl' fun j hj => ?_)
      · exact hL 0 (by simp)
      · have h := hL (j + 1) (by simp only [List.length_cons]; omega)
        have e : 6 * (j + 1) + 3 = (6 * j + 3) + 1 + 1 + 1 + 1 + 1 + 1 := by omega
        rw [e] at h
        simpa only [List.getD_cons_succ, List.getElem_cons_succ] using h

variable (T : TierI)

/-! ## `xc_pins` at `P0C` -/

/-- **`ib_target_pins`' records as a copy beside the arguments' records** at `P0C`: SHAPE header, member, CS and
RS arrays (the recursors' LPS lists), the block's LPS list from the chunks; the block from BLOCK's words with
`hBlk`. -/
theorem xc_pins_P0C (nd ndP : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a)
    (hBlk : a.a.b.top ≤ a.a.b.bw.length ∧ a.a.b.bb.toNat + 8 * a.a.b.bw.length < 2 ^ 64) :
    ∃ Z, (P0C T nd).sig.xcells a.a ⊢
      (sigAt (Pins.pinsSig ndP) (pAOf T a)).xcells (pAOf T a) ∗ Z ∗ (P0C T nd).sig.xcells a.a := by
  obtain ⟨s0, ⟨-, -, ⟨-, hW⟩, -⟩, ⟨-, -, ⟨hR, -, hb⟩, -⟩⟩ := ha
  obtain ⟨hS, -⟩ := shOf_spec hW
  refine ⟨anyHeap, ?_⟩
  show ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells ⊢
    Pins.pinsCells (pAOf T a) ∗ anyHeap ∗ (ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells)
  have hc : Copy (ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells) (Pins.pinsCells (pAOf T a)) := by
    unfold Pins.pinsCells
    refine Copy.star ?_ (Copy.star ?_ (Copy.star ?_ (Copy.star ?_ (Copy.star ?_ ?_))))
    · unfold Pins.ShapeRO
      refine Copy.pure ⟨hS.hlen, hS.k, hS.nc, hS.nr, hS.elim, hS.large, ?_⟩ (Copy.ro _ hS.hdrIn)
      have := inRO_rd hR hS.hdrIn
      rw [hS.hlen] at this; exact this
    · unfold Pins.MembRO
      have hMs : MsNames a.a.p (shOf a.a).2.1 := by
        unfold MsNames
        refine ⟨hS.mlen, fun t ht => ?_⟩
        have ht' : t < a.a.p.members.length := ht
        rw [show a.a.p.memberNames.getD t 0 = (a.a.p.members[t]'ht').cvT.name by
          simp [BlockShape.memberNames, ht']]
        exact (hS.mem t ht').name
      exact Copy.ex (shOf a.a).2.1 (Copy.pure ⟨hMs, inRO_rd hR hS.mwIn⟩ (Copy.ro _ hS.mwIn))
    · unfold CsRO
      exact Copy.ex (shOf a.a).2.2.1 (Copy.pure ⟨hS.cs, fun _ _ => trivial, inRO_rd hR hS.cwIn⟩
        (Copy.ro _ hS.cwIn))
    · unfold Pins.RsRO
      have hRN : Pins.RsName a.a.p (shOf a.a).2.2.2 := by
        unfold Pins.RsName; exact ⟨hS.rlen, fun j hj => (hS.recs j hj).name⟩
      have hRT : RsTgt a.a.p (shOf a.a).2.2.2 := by
        unfold RsTgt; exact ⟨hS.rlen, fun j hj => (hS.recs j hj).tgt⟩
      refine Copy.ex (shOf a.a).2.2.2 (Copy.pure ⟨hRN, hRT, inRO_rd hR hS.rwIn⟩ ?_)
      exact Copy.star (Copy.ro _ hS.rwIn)
        (Copy.rsLps _ hR _ _ hS.rlen fun j hj => (hS.recs j hj).lps.2)
    · exact Copy.lps _ hR hS.lps.2
    · obtain ⟨o, ho, hat⟩ := hS.blockAt
      unfold Pins.BlockRO
      exact Copy.ex a.a.b.bb (Copy.ex a.a.b.bw (Copy.ex a.a.b.top (Copy.ex o
        (Copy.pure ⟨ho, hat, hBlk.1, hBlk.2, hb⟩ (Copy.cells _ _ _)))))
  exact hc

/-- **`LawsE` at `P0C`**, `xc_pins` discharged; BLOCK's two facts named (`hBlk`: GenIn v3's last conjuncts). -/
theorem lawsE_P0C' (nd ndP nc : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a)
    (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hBlk : a.a.b.top ≤ a.a.b.bw.length ∧ a.a.b.bb.toNat + 8 * a.a.b.bw.length < 2 ^ 64) :
    LawsE T (P0C T nd) a (sigAt (Pins.pinsSig ndP) (pAOf T a)) (pAOf T a)
      (sigAt (StreamRecs.srSig nc) (sAOf T a)) (sAOf T a) :=
  lawsE_P0C T nd ndP nc a ha hnP hnS (xc_pins_P0C T nd ndP a ha hBlk)

theorem blk_of_entOK (nd : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a) :
    a.a.b.top ≤ a.a.b.bw.length ∧ a.a.b.bb.toNat + 8 * a.a.b.bw.length < 2 ^ 64 := by
  obtain ⟨s0, ⟨-, -, ⟨⟨-, -, -, -, -, -, hIn, -⟩, -⟩, -⟩, -⟩ := ha
  exact ⟨hIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **`LawsE` at `P0C`**, every field discharged from the entry's facts. -/
theorem lawsE_P0C_full (nd ndP nc : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a)
    (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd) :
    LawsE T (P0C T nd) a (sigAt (Pins.pinsSig ndP) (pAOf T a)) (pAOf T a)
      (sigAt (StreamRecs.srSig nc) (sAOf T a)) (sAOf T a) :=
  lawsE_P0C' T nd ndP nc a ha hnP hnS (blk_of_entOK T nd a ha)

/-! ## agf's `made_formers_ft` at `madeC` -/

/-- **agf's `made_formers_ft` at `madeC`**: `ib_alloc`'s `round8 4k` bytes at the old top become formerTys
(nothing filled yet) and the rest of its block. -/
theorem made_formers_ft_P0C (nd : Nat) (a : IArgs T GA) (t s s' : MachineData) (g : G T)
    (hC : Common T (P0C T nd) a t s g) (_hP : Prog T a .formers g)
    (_hC' : Common T (P0C T nd) a t s' (RAgf.gFt T a g)) (hle : g.rt.toNat + round8 (4 * a.a.p.k) ≤ a.rl.toNat) :
    (P0C T nd).made .formers a g ∗ memRegion g.rt (round8 (4 * a.a.p.k)) ⊢
      (P0C T nd).made .ft a (RAgf.gFt T a g) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨s0, -, -, -, hRA, -, -⟩, -, hwl, -, -, -, -, -, -, -, -, -, -, hrt, hroom⟩ := hC
  have hw4 : slotW T (RAgf.gFt T a g) 4 = g.rt := by
    show (g.w.set 4 g.rt).getD 4 0#64 = g.rt
    simp [List.getD_eq_getElem?_getD, List.getElem?_set, hwl]
  have hr8 : 4 * a.a.p.k ≤ round8 (4 * a.a.p.k) := by unfold round8; omega
  have hlt := a.rl.isLt
  have hgt : (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))).toNat = g.rt.toNat + round8 (4 * a.a.p.k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwr : WrOK g.rt (4 * a.a.p.k) := by
    have h1 := (hRA.mono hrt hroom.le2).2.2.2
    exact h1.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  have hj : (RAgf.gFt T a g).j = 0 := rfl
  have hrt' : (RAgf.gFt T a g).rt = g.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k)) := rfl
  rw [madeC_formers, madeC_ft]
  unfold ftPart
  rw [hw4, hj, hrt']
  refine entails_trans ?_ (sepExists_intro ([] : List (BitVec 32)))
  refine entails_trans ?_ (pure_intro ⟨rfl, by simp, Nat.zero_le _, hrt, ?_, hwr⟩)
  · show _ ⊢ memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ X86WP.Heap.pointsToWords32 g.rt [] ∗
      memRegion (g.rt + BitVec.ofNat 64 (4 * 0))
        ((g.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))).toNat - (g.rt.toNat + 4 * 0))
    rw [hgt, Nat.mul_zero, Nat.add_zero, BitVec.add_zero, Nat.add_sub_cancel_left]
    have e : X86WP.Heap.pointsToWords32 g.rt [] = SepProp.emp := rfl
    (rw [e, emp_sepConj]) <;> exact entails_refl _
  · rw [hgt]; show g.rt.toNat + 4 * a.a.p.k ≤ _; omega

/-- **`P` is a copy of records of the chunks** (v4: `R` and `R32`). -/
def agf_Cp (R : RO) (R32 : RO32) (P : SepProp) : Prop :=
  ROCells R ∗ ROCells32 R32 ⊢ (ROCells R ∗ ROCells32 R32) ∗ P

omit [XHost] in
theorem agf_Cp_emp (R : RO) (R32 : RO32) : agf_Cp R R32 emp := by
  intro h hh; rw [sepConj_emp]; exact hh

omit [XHost] in
theorem agf_Cp_sep {R : RO} {R32 : RO32} {P Q : SepProp} (hP : agf_Cp R R32 P) (hQ : agf_Cp R R32 Q) :
    agf_Cp R R32 (P ∗ Q) :=
  entails_trans hP (entails_trans (sepConj_mono_left hQ) (Entails.of_eq (by ac_rfl)))

omit [XHost] in
theorem agf_Cp_pure {R : RO} {R32 : RO32} {φ : Prop} {P : SepProp} (hφ : φ) (hP : agf_Cp R R32 P) :
    agf_Cp R R32 (⌜φ⌝ ∗ P) :=
  entails_trans hP (sepConj_mono_right (pure_intro hφ))

omit [XHost] in
theorem agf_Cp_ex {α : Sort _} {R : RO} {R32 : RO32} {P : α → SepProp} (x : α) (hP : agf_Cp R R32 (P x)) :
    agf_Cp R R32 (∃∗ y, P y) :=
  entails_trans hP (sepConj_mono_right (sepExists_intro x))

omit [XHost] in
theorem agf_Cp_words {R : RO} {R32 : RO32} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    agf_Cp R R32 (a ↦₆₄ᵣ* rec) :=
  entails_trans (sepConj_mono_left (ro_take h)) (Entails.of_eq (by ac_rfl))

omit [XHost] in
theorem agf_roPlain_w32 : ∀ (a : BitVec 64) (vs : List (BitVec 32)), ROPlain (a ↦₃₂ᵣ* vs)
  | _, [] => ROPlain.emp
  | a, v :: vs => by
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact (ROPlain.pointsTo32RO a v).sepConj (agf_roPlain_w32 _ vs)

omit [XHost] in
/-- **A copy of a run of a u32 chunk**, the chunk staying whole. -/
theorem agf_chunk32_take (b : BitVec 64) (ws : List (BitVec 32)) (o : Nat) (rec : List (BitVec 32))
    (h : o + rec.length ≤ ws.length) (hr : rec = (ws.drop o).take rec.length) :
    (b ↦₃₂ᵣ* ws) ⊢ (b ↦₃₂ᵣ* ws) ∗ ((b + BitVec.ofNat 64 (4 * o)) ↦₃₂ᵣ* rec) := by
  have e : (b ↦₃₂ᵣ* ws) = ((b + BitVec.ofNat 64 (4 * o)) ↦₃₂ᵣ* rec) ∗
      ((b ↦₃₂ᵣ* ws.take o) ∗ ((b + BitVec.ofNat 64 (4 * o) + BitVec.ofNat 64 (4 * rec.length)) ↦₃₂ᵣ*
        (ws.drop o).drop rec.length)) := by
    conv => lhs; rw [← List.take_append_drop o ws, ← List.take_append_drop rec.length (ws.drop o)]
    rw [words32RO_append, words32RO_append, ← hr, List.length_take, Nat.min_eq_left (by omega),
      sepConj_left_comm]
  rw [e]
  exact entails_trans (sepConj_mono_left (Lend.dup (agf_roPlain_w32 _ rec))) (Entails.of_eq (by ac_rfl))

omit [XHost] in
/-- **A copy of a run of the u32 chunks**, the chunks staying whole. -/
theorem agf_ro32_take {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws) :
    ROCells32 R32 ⊢ ROCells32 R32 ∗ (a ↦₃₂ᵣ* ws) := by
  induction R32 with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROCells32]
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact entails_trans (sepConj_mono_left (agf_chunk32_take _ _ o ws hl hr)) (Entails.of_eq (by ac_rfl))
    · exact entails_trans (sepConj_mono_right (ih ⟨c', hc', o, rfl, hl, hr⟩)) (Entails.of_eq (by ac_rfl))

/-- A run of the u32 chunks is readable when the chunks are. -/
theorem agf_inRO32_rd {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (hR : ROAcc32 R32)
    (h : InRO32 R32 a ws) : RdOK a (4 * ws.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  have hcR : RdOK c.1 (4 * c.2.length) := by
    induction R32 with
    | nil => cases hc
    | cons d R ih =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hR.1
      · exact ih hR.2 hc'
  intro j hj
  have := hcR (4 * o + j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  exact this

/-- **A u32 list of the u32 chunks** (`U32In`, v4): its `HsRO` view. -/
theorem agf_Cp_hs {R : RO} {R32 : RO32} {L : BitVec 64} {hs : List Handle} (h : U32In R32 L hs)
    (hacc : ROAcc32 R32) : agf_Cp R R32 (HsRO L hs) := by
  obtain ⟨ws, hin, hmap⟩ := h
  unfold HsRO
  refine agf_Cp_ex ws (agf_Cp_pure ⟨hmap, agf_inRO32_rd hacc hin⟩ ?_)
  exact entails_trans (sepConj_mono_right (agf_ro32_take hin)) (Entails.of_eq (by ac_rfl))

/-- **An NFS cell of the chunks** (`GNfs`). -/
theorem agf_Cp_nfs {R : RO} {R32 : RO32} {c : BitVec 64} {e : NestCtorNf} (h : GNfs R R32 c e)
    (hacc : ROAcc R) (hacc32 : ROAcc32 R32) : agf_Cp R R32 (NfsRO c e) := by
  obtain ⟨nw, hin, hok, hu⟩ := h
  have hrd := inRO_rd hacc hin
  rw [hok.len] at hrd
  unfold NfsRO
  exact agf_Cp_ex nw (agf_Cp_pure ⟨hok, hrd⟩ (agf_Cp_sep (agf_Cp_words hin) (agf_Cp_hs hu hacc32)))

theorem agf_Cp_nfsCells {R : RO} {R32 : RO32} (hacc : ROAcc R) (hacc32 : ROAcc32 R32) :
    ∀ (as : List (BitVec 64)) (es : List NestCtorNf),
      (∀ i (hi : i < es.length), GNfs R R32 (as.getD i 0#64) es[i]) → agf_Cp R R32 (nfsCellsRO as es)
  | [], _, _ => agf_Cp_emp R R32
  | _ :: _, [], _ => agf_Cp_emp R R32
  | a :: as, e :: es, h => by
    show agf_Cp R R32 (NfsRO a e ∗ nfsCellsRO as es)
    exact agf_Cp_sep (agf_Cp_nfs (h 0 (by simp)) hacc hacc32)
      (agf_Cp_nfsCells hacc hacc32 as es fun i hi => h (i + 1) (by simp; omega))

/-- **A table of NFS cell addresses of the chunks** (`GTbl`). -/
theorem agf_Cp_tbl {R : RO} {R32 : RO32} {T : BitVec 64} {as : List (BitVec 64)} {es : List NestCtorNf}
    (h : GTbl R R32 T as es) (hacc : ROAcc R) (hacc32 : ROAcc32 R32) : agf_Cp R R32 (NfsTblRO T es) := by
  obtain ⟨hin, hl, hg⟩ := h
  unfold NfsTblRO
  exact agf_Cp_ex as (agf_Cp_pure ⟨hl, inRO_rd hacc hin⟩
    (agf_Cp_sep (agf_Cp_words hin) (agf_Cp_nfsCells hacc hacc32 as es hg)))

/-- **A CS array of the chunks**, its LPS lists placed by nothing (`CsRO`'s default). -/
theorem agf_Cp_cs {R : RO} {R32 : RO32} {C : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)}
    (hin : InRO R C cw) (hrep : CsRep cs cw) (hacc : ROAcc R) : agf_Cp R R32 (CsRO C cs) := by
  unfold CsRO
  exact agf_Cp_ex cw (agf_Cp_pure ⟨hrep, fun _ _ => trivial, inRO_rd hacc hin⟩ (agf_Cp_words hin))

/-- **A TMAJ record of the chunks** (`GTm`, v4). -/
theorem agf_Cp_tmaj {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {a : BitVec 64}
    {M : TargetMajor} (h : GTm R R32 b E a M)
    (hacc : ROAcc R) (hacc32 : ROAcc32 R32) : agf_Cp R R32 (TmajRO a M) := by
  obtain ⟨tm, cw, nw, hin, hok, hds, hpf, hcin, hcs, -, -, hnin, hnl, hnf⟩ := h
  have hrd := inRO_rd hacc hin
  rw [hok.len] at hrd
  unfold TmajRO TmajROw
  exact agf_Cp_ex tm (agf_Cp_pure ⟨hok, hrd⟩ (agf_Cp_sep (agf_Cp_words hin) (agf_Cp_sep (agf_Cp_hs hds hacc32)
    (agf_Cp_sep (agf_Cp_hs hpf hacc32) (agf_Cp_sep (agf_Cp_cs hcin hcs hacc)
      (agf_Cp_tbl ⟨hnin, hnl, hnf⟩ hacc hacc32))))))

/-- **An MS of the chunks** (`GMs`, v4). -/
theorem agf_Cp_ms {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} (hacc : ROAcc R)
    (hacc32 : ROAcc32 R32) :
    ∀ (a : BitVec 64) (ms : List TargetMajor), GMs R R32 b E a ms → agf_Cp R R32 (msRO a ms)
  | _, [], _ => agf_Cp_emp R R32
  | a, M :: ms, h => by
    show agf_Cp R R32 (TmajRO a M ∗ msRO (a + 64#64) ms)
    refine agf_Cp_sep (agf_Cp_tmaj (b := b) (E := E) ?_ hacc hacc32)
      (agf_Cp_ms (b := b) (E := E) hacc hacc32 (a + 64#64) ms fun c hc => ?_)
    · have := h 0 (by simp)
      rw [show 64 * 0 = 0 from rfl, BitVec.add_zero] at this
      exact this
    · have := h (c + 1) (by simp; omega)
      rw [show a + BitVec.ofNat 64 (64 * (c + 1)) = a + 64#64 + BitVec.ofNat 64 (64 * c) by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega] at this
      exact this

/-- **agf's `xcells` at `P0C`** (the COPY form of `RAgf.Laws.xcells`): the SHAPE header (`GShape`'s `hdr`) and the
MS (`GAW`'s `GMs` at `RD_MS`) read-only as a copy beside the argument records `ROCells R ∗ ROCells32 R32 ∗
b.cells`, the leftover `anyHeap`; the header's facts from `GShape`. -/
theorem agf_xcells_P0C (nd : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a) :
    ∃ (hdr : List (BitVec 64)) (Z : SepProp),
      ((P0C T nd).sig.xcells a.a ⊢ (a.a.pa ↦₆₄ᵣ* hdr) ∗ msRO a.a.msA a.a.ms ∗ Z ∗ (P0C T nd).sig.xcells a.a) ∧
      RdOK a.a.pa (8 * hdr.length) ∧ hdr.length = shWords ∧ ShK a.a.p hdr ∧ ShNC a.a.p hdr ∧
      ShResSort a.a.p hdr ∧ ShLarge a.a.p hdr ∧ shMembers hdr = a.a.membA := by
  obtain ⟨s0, ⟨-, -, ⟨-, hW⟩, -⟩, ⟨-, -, ⟨hR, hR32, -⟩, -⟩⟩ := ha
  obtain ⟨hS, hmA⟩ := shOf_spec hW
  obtain ⟨-, rdw, -, -, -, -, -, -, hGMs, -, hmsA⟩ := hW
  have hc : agf_Cp a.a.R a.a.R32 ((a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗ msRO a.a.msA a.a.ms) := by
    refine agf_Cp_sep (agf_Cp_words hS.hdrIn) ?_
    rw [hmsA]
    exact agf_Cp_ms hR hR32 _ _ hGMs
  refine ⟨(shOf a.a).1, anyHeap, ?_, inRO_rd hR hS.hdrIn, hS.hlen, hS.k, hS.nc, hS.resSort, hS.large, hmA.symm⟩
  show ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells ⊢
    (a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗ msRO a.a.msA a.a.ms ∗ anyHeap ∗
      (ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells)
  refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
  refine entails_trans (sepConj_mono_left hc) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (entails_anyHeap SepProp.emp))))
  rw [emp_sepConj]
  exact Entails.of_eq (by ac_rfl)

/-- **agf's `Laws` at `P0C`**, every field but `xcells` (the SHAPE header and the MS read-only as a copy beside
the records, given; `agfLaws_P0C_full` gives it by `agf_xcells_P0C`). -/
theorem agfLaws_P0C (nd : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a) (h32 : 32 ≤ nd)
    (hxc : ∃ (hdr : List (BitVec 64)) (Z : SepProp),
      ((P0C T nd).sig.xcells a.a ⊢ (a.a.pa ↦₆₄ᵣ* hdr) ∗ msRO a.a.msA a.a.ms ∗ Z ∗ (P0C T nd).sig.xcells a.a) ∧
      RdOK a.a.pa (8 * hdr.length) ∧ hdr.length = shWords ∧ ShK a.a.p hdr ∧ ShNC a.a.p hdr ∧
      ShResSort a.a.p hdr ∧ ShLarge a.a.p hdr ∧ shMembers hdr = a.a.membA) :
    RAgf.Laws T (P0C T nd) a where
  made_any_step _ _ _ _ _ _ := entails_refl _
  made_any_guard _ _ _ _ _ _ := entails_refl _
  made_guard_formers _ _ _ _ _ := entails_refl _
  made_formers_ft t s s' g hC hP hC' hle := made_formers_ft_P0C T nd a t s s' g hC hP hC' hle
  xcells := hxc
  resSort := by
    obtain ⟨s0, ⟨-, -, ⟨⟨-, -, -, -, -, -, -, hLive⟩, -⟩, -⟩, -⟩ := ha
    exact Option.isSome_iff_exists.mp hLive.2.1
  need := by show 160 ≤ nd + 128; omega

/-- **agf's `Laws` at `P0C`**, every field discharged (`xcells` by `agf_xcells_P0C`). -/
theorem agfLaws_P0C_full (nd : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a) (h32 : 32 ≤ nd) :
    RAgf.Laws T (P0C T nd) a :=
  agfLaws_P0C T nd a ha h32 (agf_xcells_P0C T nd a ha)

/-! ## The assembly with the entry's laws discharged -/

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code) in
/-- **`ib_gen_rec_check` meets v8's `genRecC T L nd`**: `ib_gen_rec_check_meets_P0C` with v8's entry fact
`L.img a.x.env = a.a.E` in hand beside `EntOK` in the region `ft`'s hypothesis `hT`
(`ib_gen_rec_check_meets_of_lawsE`). -/
theorem ib_gen_rec_check_meets_P0CE (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat) (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hLA : ∀ a, EntOK T (P0C T nd) a → RAgf.Laws T (P0C T nd) a)
    (hLM : ∀ a, EntOK T (P0C T nd) a → RMcCc.Laws T (P0C T nd) a)
    (hLK : ∀ a, EntOK T (P0C T nd) a → RFc.Laws T (P0C T nd) a (G4T.FSpec.fySig nB nF nI).need nP nZ)
    (hT : ∀ a, EntOK T (P0C T nd) a → L.img a.x.env = a.a.E → ∀ R ra t g,
      (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ft g))
    (hD : ∀ a, EntOK T (P0C T nd) a → ∀ R ra t g,
      (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ed g)) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") :=
  ib_gen_rec_check_meets_of_lawsE T L nd hk ndP nc hpins hsr hle hia nB nF nI nP nZ hfy hlp hlz
    (pAOf T) (fun _ => ⟨rfl, rfl⟩) (sAOf T) (fun _ => rfl)
    (fun a ha => lawsE_P0C_full T nd ndP nc a ha hnP hnS) hLA hLM hLK hT hD

end ConLecheX86.F2.Prove.F11.Dgen
