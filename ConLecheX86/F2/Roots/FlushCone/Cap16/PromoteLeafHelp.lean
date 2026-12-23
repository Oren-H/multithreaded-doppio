import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Cap16.GoLeafArms

/-- `Cap16.GoLeafArms.decl_intern` at `intern2`. -/
theorem decl_intern {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.decl = st.decl := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · rfl
  · rfl

/-- `Cap16.GoLeafArms.decl_intern` at `internC2`. -/
theorem decl_internC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.decl = st.decl := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · rfl
  · rfl
  · rfl

/-- `Cap16.GoLeafArms.litRes_intern` at `intern2`. -/
theorem litRes_intern {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hi : st.intern2 v = some (h, st'))
    (hl : ConLecheX86.Prove.Store.LitResOK st lr) : ConLecheX86.Prove.Store.LitResOK st' lr := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hl
  · exact hl

/-- `Cap16.GoLeafArms.litRes_intern` at `internC2`. -/
theorem litRes_internC2 {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64}
    (hi : st.internC2 v = some (h, st')) (hl : ConLecheX86.Prove.Store.LitResOK st lr) :
    ConLecheX86.Prove.Store.LitResOK st' lr := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hl
  · exact hl
  · exact hl

end ConLecheX86.F2.Prove.Cap16.GoLeafArms
