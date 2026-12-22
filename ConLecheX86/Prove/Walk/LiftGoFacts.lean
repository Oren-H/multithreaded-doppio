import ConLecheX86.Prove.Walk.LiftGoCuts
import ConLecheX86.M3a.InstRevLink

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Walk.LiftGo

open ConLecheX86.Prove.Walk

/-- **A viewed node's words in the image**: its header word stands for it (with the store's header at `h`), its
field words are `FieldsOK`, and it lies inside the arena (`h + words ≤ length`, `h < 2^32`). -/
theorem node_words {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (∃ res, HdrOK (img.ws.getD h 0) (.e v) (st.hdrD h) res) ∧ FieldsOK img.ws h (.e v) ∧
      h + (Node.e v).words ≤ img.ws.length ∧ h < 2 ^ 32 := by
  have hn : st.node? h = some (.e v) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i w hw; cases hv; exact hw
    · cases hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hhdr, hf⟩ := hok.arena.node h ent hent
  have hd : st.hdrD h = ent.hdr := by
    simp only [Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]
  have hspan := hok.wf.span h ent hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  have hb := handle_bounds hok.wf hn
  rw [hev] at hhdr hf hspan
  refine ⟨⟨st.resBit h, by rw [hd]; exact hhdr⟩, hf, Nat.le_trans hspan.2 (by omega), hb.2⟩

/-- The low byte of a word is its field `[0, 8)`. -/
theorem tag_byte (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = fld w 0 8 := by
  simp only [BitVec.toNat_setWidth, fld, Nat.pow_zero, Nat.div_one]

/-- The text's range read is the header's `lbr` (D10: bits 16..31). -/
theorem range_half {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : fld (img.ws.getD h 0) 16 16 = st.lbr h := by
  obtain ⟨⟨res, hh⟩, -⟩ := node_words hok hv
  exact hh.lbr

/-- **The cutoff test of the text is the model's**: below `satLbr`, `range(x) ≤ c` iff `lbrCut`. -/
theorem cut_iff {st : Store} {x : Handle} {c : Nat} (hc : c < satLbr) :
    lbrCut st x c = decide (st.lbr x ≤ c) := by
  unfold lbrCut
  by_cases h : st.lbr x ≤ c
  · have : st.lbr x < satLbr := by omega
    simp [h, this]
  · simp [h]

/-- The key register of `lift_go__miss`: `rsi << 32 | rdi` with `rdi < 2^32`, `rsi < 2^32` is `liftKey`. -/
theorem key_or {rdi rsi : BitVec 64} (h1 : rdi.toNat < 2 ^ 32) (h2 : rsi.toNat < 2 ^ 32) :
    (rsi <<< 32 ||| rdi) = liftKey rdi.toNat rsi.toNat :=
  key_regs rfl rfl h1 h2

/-- The keys of two visits in range are equal only for the same visit. -/
theorem liftKey_inj {e c e' c' : Nat} (he : e < 2 ^ 32) (hc : c < 2 ^ 16) (he' : e' < 2 ^ 32) (hc' : c' < 2 ^ 16)
    (h : liftKey e c = liftKey e' c') : e = e' ∧ c = c' := by
  have := congrArg BitVec.toNat h
  simp only [liftKey, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The mask `-16` clears the low four bits. -/
theorem and_m16_toNat (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, and_mask]
  have := y.isLt
  omega

/-- **The slot address of the text** (`((key * HC) >> 44) & -16`, plus the area's address, plus kind 3's offset) is
the area's byte `16 j`, `j = kslot 3 (slotOf key)`, with no wrap. -/
theorem slot_addr (wbase key : BitVec 64) (hw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    (wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + 3145728#64).toNat =
      wbase.toNat + 16 * kslot liftKind (slotOf key) := by
  have hs := slotOf_lt key
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold slotOf WHC
    rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  have hw' := wbase.isLt
  unfold kslot liftKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat]
  omega

open ConLecheX86.Link in
/-- A bound variable past the cutoff, at a cursor below the saturation: `c ≤ i < 2^16`. -/
theorem bvar_lt {st : Store} (hwf : st.WF) {h : Handle} {i c : Nat} (hv : st.viewE? h = some (.bvar i))
    (hcut : lbrCut st h c = false) (hc : c < satLbr) : c ≤ i ∧ i < 2 ^ 16 := by
  refine ⟨not_cut_bvar hwf hv hcut hc, ?_⟩
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

open ConLecheX86.Link in
/-- A projection's range is its structure's, so its cutoff is its structure's. -/
theorem proj_cut {st : Store} (hwf : st.WF) {h sn e : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) : lbrCut st e c = lbrCut st h c := by
  have hl : st.lbr h = st.lbr e := by simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]
  simp only [lbrCut, hl]

end ConLecheX86.Prove.Walk.LiftGo
