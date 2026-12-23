import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.F7.SlcBytes
import ConLecheX86.Prove.Store.GenVarLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Store

namespace ConLecheX86.F2.Prove.F7.ByteLit

/-- Word 1 of a literal node in the image. -/
theorem word1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h w : Nat}
    (hv : st.viewE? h = some (.strLit w)) : u64At img.us (h + 2) = pack w 0 := (live_facts2 hok hv).2.1

/-- The handle of the bytes is a STRING node, below `2^32`. -/
theorem kid_bytes {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h w : Nat}
    (hv : st.viewE? h = some (.strLit w)) : (st.viewB? (litKid w)).isSome ∧ litKid w < 2 ^ 32 := by
  refine ⟨?_, (lit_bounds hok.wf2 hv).2.1⟩
  have hwf := hok.wf
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  dsimp only at hd
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [hd] at hs
  by_cases hw : w < byteMark
  · rw [ite_eq_left hw] at hs
    obtain ⟨x, hx⟩ : ∃ x, st.decodeS w = some x := by
      cases h' : st.decodeS w with
      | none => rw [h'] at hs; simp at hs
      | some x => exact ⟨x, rfl⟩
    have : st.viewB? w = some x.toUTF8 := ConLecheX86.Link.decodeB_of_decodeS hx
    rw [litKid, ite_eq_left hw, this]; rfl
  · rw [ite_eq_right hw] at hs
    rw [litKid, ite_eq_right hw]
    have h2 : (st.decodeB (w - byteMark)).isSome := by simpa using hs
    exact h2

/-- The low half of word 1. -/
theorem word_lo {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h w : Nat}
    (hv : st.viewE? h = some (.strLit w)) : img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 (litKid w) :=
  lit_lo (word1 hok hv)

/-- The high half of word 1: the kind of the literal. -/
theorem word_hi {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h w : Nat}
    (hv : st.viewE? h = some (.strLit w)) : img.us.getD (h + 3) 0#32 = if w < byteMark then 0#32 else 1#32 :=
  lit_hi (word1 hok hv) (lit_bounds hok.wf2 hv).2.2

/-- `cmpl $0` on the high half: equal, a string literal. -/
theorem lt_of_hi {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h w : Nat}
    (hv : st.viewE? h = some (.strLit w)) (hz : img.us.getD (h + 3) 0#32 = 0#32) : w < byteMark := by
  rw [word_hi hok hv] at hz
  by_cases hlt : w < byteMark
  · exact hlt
  · rw [ite_eq_right hlt] at hz; exact absurd hz (by decide)

/-- `cmpl $0` on the high half: not equal, a byte array literal. -/
theorem ge_of_hi {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h w : Nat}
    (hv : st.viewE? h = some (.strLit w)) (hz : (img.us.getD (h + 3) 0#32 == 0#32) = false) : ¬ w < byteMark := by
  intro hlt
  rw [word_hi hok hv, ite_eq_left hlt] at hz; exact absurd hz (by decide)

/-! ## The STRING node of the bytes -/

/-- Byte `b` of the 64-bit word at unit `J` is byte `b % 4` of unit `J + b / 4`. -/
theorem unit_byte (us : List (BitVec 32)) (J : Nat) {b : Nat} (hb : b < 8) :
    ((us.getD (J + b / 4) 0#32 >>> (8 * (b % 4))).setWidth 8).toNat =
      ((u64At us J >>> (8 * b)).setWidth 8).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    toNat_u64AtU, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h0 := (us.getD J 0).isLt
  have h1 := (us.getD (J + 1) 0).isLt
  have e0 : (us.getD J 0#32).toNat = (us.getD J 0).toNat := rfl
  have e1 : (us.getD (J + 1) 0#32).toNat = (us.getD (J + 1) 0).toNat := rfl
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.add_zero] at h0 h1 ⊢ <;> omega

/-- The node that a STRING node of bytes is, with its size, key words and limit. -/
theorem bytes_node {st : Store} {t : Handle} {b : ByteArray} (hb : st.viewB? t = some b) :
    ∃ v : Node, st.node? t = some v ∧ genVar v = true ∧ genOff v = 0 ∧
      genKeyWords v = BitVec.ofNat 64 b.data.toList.length :: chunk8 b.data.toList ∧
      v.units = 2 * (2 + (b.data.toList.length + 7) / 8) ∧ (v.fits = true → b.data.toList.length < 2 ^ 32) := by
  unfold Store.viewB? at hb
  split at hb
  · rename_i x hn
    cases hb
    have hlen : (utf8Bytes x).length = x.utf8ByteSize := gen_utf8Bytes_length x
    have hbl : x.toUTF8.data.toList = utf8Bytes x := rfl
    refine ⟨_, hn, rfl, rfl, ?_, ?_, ?_⟩
    · rw [hbl, hlen]; rfl
    · rw [hbl, hlen]; rfl
    · intro hf
      rw [hbl, hlen]
      simpa only [Node.fits, decide_eq_true_eq] using hf
  · rename_i b' hn
    cases hb
    have hs : b.data.toList.length = b.size := Array.length_toList
    refine ⟨_, hn, rfl, rfl, ?_, ?_, ?_⟩
    · rw [hs]; rfl
    · rw [hs]; rfl
    · intro hf
      simp only [Node.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
      rw [hs]; exact hf.1
  · cases hb

/-- **The units of the STRING node `t` of the bytes `b`**: the length in units `t + 2`, `t + 3`; byte `i` is byte `i % 4`
of unit `t + 4 + i / 4`; all inside the arena. -/
theorem bytes_at {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (hp : PayloadOK2 st img.us) {t : Nat}
    {b : ByteArray} (hb : st.viewB? t = some b) :
    u64At img.us (t + 2) = BitVec.ofNat 64 b.data.toList.length ∧
    t + 4 + 2 * ((b.data.toList.length + 7) / 8) ≤ img.us.length ∧ b.data.toList.length < 2 ^ 32 ∧
    ∀ i (hi : i < b.data.toList.length),
      ((img.us.getD (t + 4 + i / 4) 0#32 >>> (8 * (i % 4))).setWidth 8).toNat = (b.data.toList[i]'hi).toNat := by
  obtain ⟨v, hn, hgv, ho, hkw, hun, hft⟩ := bytes_node hb
  have hk := hp.key2 t v hn hgv
  generalize b.data.toList = bs at hkw hun hft ⊢
  obtain ⟨ent, he, hen⟩ := node?_eq_some hn
  have hsp := (hok.wf2.span t ent he).2
  rw [hen, hun] at hsp
  have hfit := hok.wf2.fits t ent he
  rw [hen] at hfit
  have htop := hok.wf2.top_le
  have hal := hok.arena.len
  have hkl : (genKeyWords v).length = 1 + (bs.length + 7) / 8 := by
    rw [hkw, List.length_cons, chunk8_length]; omega
  refine ⟨?_, ?_, hft hfit, ?_⟩
  · have := hk 0 (by rw [hkl]; omega)
    rw [ho, hkw] at this
    simpa using this
  · simp only [Handle] at *; omega
  · intro i hi
    have hw := hk (i / 8 + 1) (by rw [hkl]; omega)
    rw [ho, hkw, List.getD_cons_succ] at hw
    have e1 : t + 4 + i / 4 = (t + 4 + 2 * (i / 8)) + (i % 8) / 4 := by omega
    have e2 : i % 4 = (i % 8) % 4 := by omega
    rw [e1, e2, unit_byte _ _ (Nat.mod_lt _ (by omega)),
      show t + 4 + 2 * (i / 8) = t + 2 * (0 + 1 + (i / 8 + 1)) by omega, hw]
    exact chunk8_byte _ _ hi

/-- A STRING node of bytes stays one in a larger store. -/
theorem viewB_ext {st st' : Store} (hx : st.Ext st') {t : Nat} {b : ByteArray} (hb : st.viewB? t = some b) :
    st'.viewB? t = some b := hx.viewB? hb

end ConLecheX86.F2.Prove.F7.ByteLit
