import ConLecheX86.Prove.F11.DgenREntryP0

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_append)

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

/-! ## A copy beside the records -/

/-- `X` holds a copy of `V` beside itself, with something left over. -/
def Copy (X V : SepProp) : Prop := X ⊢ V ∗ anyHeap ∗ X

theorem Copy.weaken {X V V' : SepProp} (h : Copy X V) (hV : V ⊢ V' ∗ anyHeap) : Copy X V' := by
  unfold Copy at *
  refine entails_trans h ?_
  refine entails_trans (sepConj_mono_left hV) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_anyHeap anyHeap)))
  (simp only [sepConj_assoc]) <;> exact entails_refl _

theorem Copy.ro {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (Y : SepProp) (h : InRO R a rec) :
    Copy (ROCells R ∗ Y) (a ↦₆₄ᵣ* rec) := by
  unfold Copy
  refine entails_trans (sepConj_mono_left (ro_take h)) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (entails_anyHeap SepProp.emp)))
  rw [emp_sepConj]
  (simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]) <;> exact entails_refl _

/-! ## A run of words as u32 cells -/

theorem sw_lo (w : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    (w.setWidth 32).extractLsb' k 8 = w.extractLsb' k 8 := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  have : k + i < 32 := by lia
  simp [this]

theorem sw_hi (w : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    ((w >>> 32).setWidth 32).extractLsb' k 8 = w.extractLsb' (32 + k) 8 := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have : k + i < 32 := by lia
  simp only [this, decide_true, Bool.true_and]
  congr 1; lia

/-- A read-only word is its two u32 halves, low half first. -/
theorem w64RO_split32 (a w : BitVec 64) :
    (a ↦₆₄ᵣ w) = ((a ↦₃₂ᵣ w.setWidth 32) ∗ ((a + 4#64) ↦₃₂ᵣ (w >>> 32).setWidth 32)) := by
  simp only [pointsTo64RO, pointsTo32RO, sepConj_assoc]
  rw [sw_lo w 0 (by lia), sw_lo w 8 (by lia), sw_lo w 16 (by lia), sw_lo w 24 (by lia),
    sw_hi w 0 (by lia), sw_hi w 8 (by lia), sw_hi w 16 (by lia), sw_hi w 24 (by lia)]
  have e0 : a + 4#64 + 0#64 = a + 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : a + 4#64 + 1#64 = a + 5#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : a + 4#64 + 2#64 = a + 6#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : a + 4#64 + 3#64 = a + 7#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, e1, e2, e3]

/-- The u32 halves of a word list, low half first. -/
def halves : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.setWidth 32 :: (w >>> 32).setWidth 32 :: halves ws

theorem halves_length (ws : List (BitVec 64)) : (halves ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [halves, List.length_cons, ih]; lia

theorem halves_getElem (ws : List (BitVec 64)) (i : Nat) (hi : i < (halves ws).length) :
    (halves ws)[i] = u32At ws i := by
  induction ws generalizing i with
  | nil => simp [halves] at hi
  | cons w ws ih =>
    match i, hi with
    | 0, _ => simp [halves, u32At]
    | 1, _ => simp [halves, u32At]
    | j + 2, hj =>
      have hj' : j < (halves ws).length := by simp only [halves, List.length_cons] at hj; lia
      simp only [halves, List.getElem_cons_succ]
      rw [ih j hj']
      unfold u32At
      have e1 : (j + 2) % 2 = j % 2 := by lia
      have e2 : (j + 2) / 2 = j / 2 + 1 := by lia
      simp only [e1, e2, lo32, hi32, List.getD_cons_succ]

theorem w64s_w32s (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄ᵣ* ws) = (a ↦₃₂ᵣ* halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    show ((a ↦₆₄ᵣ w) ∗ ((a + 8#64) ↦₆₄ᵣ* ws)) =
      ((a ↦₃₂ᵣ w.setWidth 32) ∗ ((a + 4#64) ↦₃₂ᵣ (w >>> 32).setWidth 32) ∗
        ((a + 4#64 + 4#64) ↦₃₂ᵣ* halves ws))
    rw [w64RO_split32, ih, sepConj_assoc, show a + 4#64 + 4#64 = a + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

variable [XHost]

theorem lpsRO_of_words (L : BitVec 64) (lps : List Handle) (lw : List (BitVec 64)) (h : LpsAt lps lw)
    (hrd : RdOK L (8 * lw.length)) : (L ↦₆₄ᵣ* lw) ⊢ LpsRO L lps ∗ anyHeap := by
  obtain ⟨hl, h0, hj⟩ := h
  rw [w64s_w32s]
  have hH : (halves lw).length = 2 * lw.length := halves_length lw
  have hn : lps.length + 1 ≤ (halves lw).length := by lia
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
      · simp only [List.length_map, List.length_take]; simp only [List.length_cons] at hn; lia
      · intro j h1 h2
        simp only [List.getElem_map, List.getElem_take]
        have e := hget (j + 1) (by
          simp only [List.length_cons, List.length_take, List.length_map] at h1 ⊢; lia)
        simp only [List.getElem_cons_succ] at e
        rw [e]; exact hj j h2
    · rw [← h0]; exact (u32At lw 0).isLt
    · exact hrd.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)

theorem Copy.lps {R : RO} {L : BitVec 64} {lps : List Handle} (Y : SepProp) (hR : ROAcc R)
    (h : LpsIn R L lps) : Copy (ROCells R ∗ Y) (LpsRO L lps) := by
  obtain ⟨lw, hin, hat⟩ := h
  exact (Copy.ro Y hin).weaken (lpsRO_of_words L lps lw hat (inRO_rd hR hin))

variable (T : TierI)

/-! ## `xc_pins` at `P0C` -/

/-! ## agf's `made_formers_ft` at `madeC` -/

/-! ## The assembly with the entry's laws discharged -/

end ConLecheX86.Prove.F11.Dgen
