import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link ConLeche ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.B3

open ConLecheX86.Prove.F10.B3 (rd_and512_iff rd_tagOf_lt pack_lo32 pack_hi32)

variable {st : Store} {ws : List (BitVec 32)}

/-- The low half of the 64-bit load at unit `j` is unit `j`. -/
theorem u64At_lo32 (us : List (BitVec 32)) (j : Nat) : BitVec.setWidth 32 (u64At us j) = us.getD j 0 := by
  apply BitVec.eq_of_toNat_eq
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  simp only [BitVec.toNat_setWidth, u64At]
  rw [BitVec.toNat_append_eq_mul_add]
  show ((us.getD (j + 1) 0).toNat * 2 ^ 32 + (us.getD j 0).toNat) % 2 ^ 32 = (us.getD j 0).toNat
  omega

theorem rd_live (hwf : st.WF) (har : ArenaOK2 st ws) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    1 ≤ h ∧ h + v.words ≤ ws.length ∧ ws.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 := har.len
  simp only [Handle] at *
  omega

theorem rd_liveU (hwf : st.WF2) (har : ArenaOK2 st ws) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    2 ≤ h ∧ h + v.units ≤ ws.length ∧ ws.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 := har.len
  simp only [Handle] at *
  omega

end ConLecheX86.F2.Prove.F10.B3
