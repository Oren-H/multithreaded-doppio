import ConLecheX86.Prove.F10.B3Canon
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link ConLeche ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.B3

variable {st : Store} {ws : List (BitVec 64)}

/-- Bit 9 of a word, read through its low 32 bits and the mask `512`, is the header field `fld w 9 1`. -/
theorem rd_and512_iff (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 512#32 = 0#32) ↔ ¬ (fld w 9 1 = 1) := by
  unfold fld
  have key : (BitVec.setWidth 32 w &&& 512#32 = 0#32) ↔ w.getLsbD 9 = false := by
    constructor
    · intro h
      have := congrArg (fun x => x.getLsbD 9) h
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      by_cases h9 : i = 9
      · subst h9
        rw [BitVec.getLsbD_eq_getElem (by omega)] at h
        simp [h]
      · have : (512#32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]
          have : Nat.testBit 512 i = false := by
            rw [show (512 : Nat) = 2 ^ 9 by rfl, Nat.testBit_two_pow]
            simp; omega
          simp [this]
        simp [this]
  rw [key, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  simp

/-- Every tag fits in a byte. -/
theorem rd_tagOf_lt (v : Node) : tagOf v < 256 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]

/-- A live node lies in the arena words; the arena has at most `2 ^ 32` words. -/
theorem rd_live (hwf : st.WF) (har : ArenaOK st ws) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    1 ≤ h ∧ h + v.words ≤ ws.length ∧ ws.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 := har.len
  simp only [Handle] at *
  omega

/-- The F_LPARAM bit (bit 9 of the header word) is the store's `hasLP`. -/
theorem rd_lp (har : ArenaOK st ws) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    (BitVec.setWidth 32 (ws.getD h 0#64) &&& 512#32 = 0#32) ↔ st.hasLP h = false := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hlp : (fld (ws.getD h 0#64) 9 1 = 1) = (ent.hdr.lp = true) := (har.node h ent hent).1.lp
  have hh : st.hasLP h = ent.hdr.lp := by
    simp [Store.hasLP, Store.hdrD, Store.hdr?, hent]
  rw [rd_and512_iff, hh, hlp]
  simp

/-- The tag byte of a live node. -/
theorem rd_tag (har : ArenaOK st ws) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    BitVec.setWidth 8 (ws.getD h 0#64) = BitVec.ofNat 8 (tagOf v) := by
  have ht : fld (ws.getD h 0#64) 0 8 = tagOf v := by
    obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
    exact (har.node h ent hent).1.tag
  unfold fld at ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← ht]
  simp

/-- The field words of a live node. -/
theorem rd_fields (har : ArenaOK st ws) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    FieldsOK ws h v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact (har.node h ent hent).2

theorem pack_lo32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 32 (pack a b) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, pack_toNat ha hb, BitVec.toNat_ofNat]
  omega

theorem pack_hi32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 32 (pack a b >>> 32) = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, pack_toNat ha hb, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem node_of_decodeL {h : Handle} {u : Level} (hd : st.decodeL h = some u) :
    ∃ v, st.viewL? h = some v ∧ st.node? h = some (.l v) := by
  cases hv : st.viewL? h with
  | none => rw [Store.decodeL.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, rfl, node?_of_viewL hv⟩

theorem node_of_decodeE {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v ∧ st.node? h = some (.e v) := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, rfl, node?_of_viewE hv⟩

theorem node_of_decodeLs {h : Handle} {us : List Level} (hd : st.decodeLs h = some us) :
    ∃ hs, st.viewLs? h = some hs ∧ st.node? h = some (.ls hs) := by
  cases hv : st.viewLs? h with
  | none => unfold Store.decodeLs at hd; rw [hv] at hd; cases hd
  | some v => exact ⟨v, rfl, node?_of_viewLs hv⟩

theorem node_of_decodeN {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.viewN? h = some v ∧ st.node? h = some (.n v) := by
  cases hv : st.viewN? h with
  | none => rw [Store.decodeN.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, rfl, node?_of_viewN hv⟩

/-- A name node with tag 26 is a `num` node (4 words). -/
theorem rd_num_of_tag (har : ArenaOK st ws) {h : Handle} {v : NodeN} (hv : st.node? h = some (.n v))
    (ht : BitVec.setWidth 8 (ws.getD h 0#64) = 26#8) : ∃ p k, v = .num p k := by
  have h1 := rd_tag har hv
  rw [ht] at h1
  rcases v with _ | ⟨p, s⟩ | ⟨p, k⟩
  · simp [tagOf] at h1
  · simp [tagOf] at h1
  · exact ⟨p, k, rfl⟩

/-- Eight-bit tags of two nodes are equal iff the tags are. -/
theorem tag8_eq_iff (v w : Node) :
    BitVec.ofNat 8 (tagOf v) = BitVec.ofNat 8 (tagOf w) ↔ tagOf v = tagOf w := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at e
    have h1 := rd_tagOf_lt v
    have h2 := rd_tagOf_lt w
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  · intro h; rw [h]

end ConLecheX86.Prove.F10.B3
