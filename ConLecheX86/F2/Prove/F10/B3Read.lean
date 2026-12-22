import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.F2.Store.Views2

open ConLecheX86.Model ConLecheX86.Link ConLeche ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.B3

open ConLecheX86.Prove.F10.B3 (rd_and512_iff rd_tagOf_lt pack_lo32 pack_hi32)

variable {st : Store} {ws : List (BitVec 32)}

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
