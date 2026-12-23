import ConLecheX86.Prove.Walk.AbsGoFacts
import ConLecheX86.F2.Prove.Walk.AbsGoHCuts
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.Hand.F2.FvrLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.AbsGoH

/-- **A viewed node's units in the image**: its header unit stands for it (with the store's header at `h`), its
fields are `FieldsOK2`, and it lies inside the arena in units (`h + units ≤ length`, `h < 2^32`). -/
theorem node_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (∃ res, HdrOK (hdrAt img.us h) (.e v) (st.hdrD h) res) ∧ FieldsOK2 img.us h (.e v) ∧
      h + (Node.e v).units ≤ img.us.length ∧ h < 2 ^ 32 := by
  have hn : st.node? h = some (.e v) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i w hw; cases hv; exact hw
    · cases hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hhdr, hf⟩ := hok.arena.node h ent hent
  have hd : st.hdrD h = ent.hdr := by
    simp only [Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]
  have hspan := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  have h5 := Node.units_pos ent.node
  rw [hev] at hhdr hf hspan h5
  obtain ⟨-, hs⟩ := hspan
  refine ⟨⟨st.resBit h, by rw [hd]; exact hhdr⟩, hf, ?_, ?_⟩ <;> simp only [Handle] at hs h5 ⊢ <;> omega

/-- The text's F_FVAR read (bit 8 of the header unit) is the header's `fv`. -/
theorem fv_bit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (fld (hdrAt img.us h) 8 1 = 1) = (st.hasFV h = true) := by
  obtain ⟨⟨res, hh⟩, -⟩ := node_words hok hv
  exact hh.fv

/-- A 32-bit unit masked by `2^i` (`i < 32`) is zero iff bit `i` of the unit, zero-extended, is clear. -/
theorem unit_bit_iff (u : BitVec 32) {i : Nat} (hi : i < 32) :
    (u &&& BitVec.twoPow 32 i = 0#32) ↔ fld (u.setWidth 64) i 1 = 0 := by
  have hb : fld (u.setWidth 64) i 1 = if u.getLsbD i then 1 else 0 := by
    have e : (u.setWidth 64).toNat = u.toNat := by
      simp only [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := u.isLt; omega)
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp only [fld, Nat.pow_one, e]
    rcases Nat.mod_two_eq_zero_or_one (u.toNat / 2 ^ i) with h | h <;> simp [h]
  rw [hb]
  constructor
  · intro h
    have := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero] at this
    simp [hi] at this
    simp [BitVec.getLsbD_eq_getElem hi, this]
  · intro h
    have hi0 : u.getLsbD i = false := by
      cases hw : u.getLsbD i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero]
    by_cases hij : i = j
    · subst hij; rw [hi0]; simp
    · simp [hij]

/-- The text's F_FVR read (bit 11 of the header unit) is the model's `fvrOf`. -/
theorem fvr_bit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle}
    (hd : (st.decodeE h).isSome) : (fld (hdrAt img.us h) 11 1 = 1) = (fvrOf st h = true) := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [← ConLecheX86.Hand.F2.FvrLink.ArenaOK2.bit11_eq_fvrOf hok.wf2 hok.arena hE, bit11, decide_eq_true_eq]

/-- The text's mask at the depth `d`: `256` (F_FVAR) below `8`, `2048` (F_FVR, bit 11) from `8`. -/
def tmask (d : Nat) : BitVec 32 := if d < 8 then 256#32 else 2048#32

/-- From `d = 8` the mask is `2048` (F_FVR), the constant that `abs_goh` tests. -/
theorem tmask_hi {d : Nat} (h8 : 8 ≤ d) : tmask d = 2048#32 := by
  unfold tmask; exact if_neg (by omega)

/-- **The text's cutoff test is `absTCut`**: the header unit of a viewed node masked by `tmask d` is zero
iff the text's cut holds. -/
theorem tcut_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hd : (st.decodeE h).isSome) (d : Nat) :
    (img.us.getD h 0#32 &&& tmask d = 0#32) ↔ absTCut st d h = true := by
  have e : (img.us.getD h 0#32).setWidth 64 = hdrAt img.us h := rfl
  unfold tmask
  by_cases h8 : d < 8
  · rw [ite_eq_left h8, absTCut_lt h8, show (256#32 : BitVec 32) = BitVec.twoPow 32 8 by decide,
      unit_bit_iff _ (by decide), e, ConLecheX86.Prove.Walk.AbsGo.cut_fv]
    have hfv := fv_bit hok hv
    have hlt : fld (hdrAt img.us h) 8 1 < 2 := by unfold fld; exact Nat.mod_lt _ (by decide)
    cases hb : st.hasFV h
    · rw [hb] at hfv
      simp only [Bool.not_false, iff_true]
      have : ¬ fld (hdrAt img.us h) 8 1 = 1 := by rw [hfv]; simp
      omega
    · rw [hb] at hfv
      simp only [Bool.not_true, Bool.false_eq_true, iff_false]
      have : fld (hdrAt img.us h) 8 1 = 1 := by rw [hfv]
      omega
  · rw [ite_eq_right h8, absTCut_ge (by omega), show (2048#32 : BitVec 32) = BitVec.twoPow 32 11 by decide,
      unit_bit_iff _ (by decide), e]
    have hfr := fvr_bit hok hd
    have hlt : fld (hdrAt img.us h) 11 1 < 2 := by unfold fld; exact Nat.mod_lt _ (by decide)
    cases hb : fvrOf st h
    · rw [hb] at hfr
      simp only [Bool.not_false, iff_true]
      have : ¬ fld (hdrAt img.us h) 11 1 = 1 := by rw [hfr]; simp
      omega
    · rw [hb] at hfr
      simp only [Bool.not_true, Bool.false_eq_true, iff_false]
      have : fld (hdrAt img.us h) 11 1 = 1 := by rw [hfr]
      omega

/-- The text's test not zero: the text walks the node (`absTCut` false). -/
theorem tcut_false {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hd : (st.decodeE h).isSome) (d : Nat)
    (hnz : (img.us.getD h 0#32 &&& tmask d == 0#32) = false) : absTCut st d h = false := by
  cases hb : absTCut st d h
  · rfl
  · exfalso
    have h0 := (tcut_iff hok hv hd d).2 hb
    rw [h0] at hnz
    exact absurd hnz (by decide)

/-- The text's cutoff holds: the walk's entry returns the node and the store (the model's cut holds there). -/
theorem awrE_tcut {d k : Nat} {st : Store} {x : Handle} {c : Nat} (hc : absTCut st d x = true) :
    awrE d k x c st = some (x, st) := by
  rw [awrE, ite_eq_left (absCut_of_absTCut hc)]

/-- The text's cut of a projection is its struct's (both header bits are the struct's). -/
theorem proj_tcut {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h sn e : Handle} {i : Nat} (d : Nat)
    (hv : st.viewE? h = some (.proj sn i e)) (hdh : (st.decodeE h).isSome) (hde : (st.decodeE e).isSome) :
    absTCut st d e = absTCut st d h := by
  obtain ⟨Eh, hEh⟩ := Option.isSome_iff_exists.mp hdh
  obtain ⟨Ee, hEe⟩ := Option.isSome_iff_exists.mp hde
  have hb : bit11 img.us h = bit11 img.us e := ConLecheX86.Hand.F2.FvrLink.fvrW_of_view hok.arena hv
  have hf : fvrOf st e = fvrOf st h := by
    rw [← ConLecheX86.Hand.F2.FvrLink.ArenaOK2.bit11_eq_fvrOf hok.wf2 hok.arena hEh,
      ← ConLecheX86.Hand.F2.FvrLink.ArenaOK2.bit11_eq_fvrOf hok.wf2 hok.arena hEe, hb]
  unfold absTCut
  rw [ConLecheX86.Prove.Walk.AbsGo.proj_cut hok.wf hv, hf]

end ConLecheX86.F2.Prove.Walk.AbsGoH
