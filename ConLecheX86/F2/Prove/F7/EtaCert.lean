import ConLecheX86.Prove.F7.EtaCert
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.EtaCert

open ConLecheX86.Prove.F7.EtaCert (tag_lt)

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_val {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := tag_lt e
  have h0 := (ws.getD h 0).isLt
  have ht' : (ws.getD h 0).toNat % 256 = tagOf (.e e) := by
    have := ht; unfold ConLecheX86.Prove.Store.fld hdrAt at this
    simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at this
    rw [Nat.mod_eq_of_lt (by omega : (ws.getD h 0).toNat < 2 ^ 64)] at this
    exact this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The tag byte, zero-extended to 64 bits (`movzbl`), is the tag. -/
theorem rcx_tag {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)))).toNat = tagOf (.e e) := by
  rw [tag_val har hv]
  have := tag_lt e
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem app_of_tag5 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (h5 : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) = 5#32) :
    ∃ f a, e = .app f a := by
  rw [tag_val har hv] at h5
  cases e <;> simp [tagOf] at h5 <;> exact ⟨_, _, rfl⟩

theorem notapp_of_tag {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (h5 : (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) == 5#32) = false) :
    ∀ f a, e ≠ .app f a := by
  rw [tag_val har hv] at h5
  rintro f a rfl
  simp [tagOf] at h5

theorem forall_of_tag7 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) = 7#32) :
    ∃ a c, e = .forallE a c := by
  rw [tag_val har hv] at h7
  cases e <;> simp [tagOf] at h7 <;> exact ⟨_, _, rfl⟩

theorem notforall_of_tag {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (h7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) == 7#32) = false) :
    ∀ a c, e ≠ .forallE a c := by
  rw [tag_val har hv] at h7
  rintro a c rfl
  simp [tagOf] at h7

end ConLecheX86.F2.Prove.F7.EtaCert
