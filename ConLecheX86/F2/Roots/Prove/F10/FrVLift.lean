import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F10.FrMain

/-- `FrMain.intern_declOf` at `intern2`. -/
theorem intern_declOf {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) (n : Handle) :
    st'.declOf n = st.declOf n := by
  have hd : st'.decl = st.decl := by
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · rfl
    · rfl
  unfold Store.declOf; rw [hd]

/-- `FrMain.intern_declOf` at `internC2` (the image at the present base). -/
theorem intern_declOfC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) (n : Handle) :
    st'.declOf n = st.declOf n := by
  have hd : st'.decl = st.decl := by
    rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · rfl
    · rfl
    · rfl
  unfold Store.declOf; rw [hd]

end ConLecheX86.F2.Prove.F10.FrMain
