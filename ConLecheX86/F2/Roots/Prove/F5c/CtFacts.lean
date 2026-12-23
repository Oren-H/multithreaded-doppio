import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F5c.CtFacts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F5c.CtAt.Facts

open ConLecheX86.Prove.F5c.CtAt.Facts (LitEq LitEq.refl)

/-- `CtAt.Facts.intern_lits` at `intern2`. -/
theorem intern_lits {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    LitEq st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact LitEq.refl _
  · exact ⟨rfl, rfl⟩

/-- `CtAt.Facts.intern_lits` at `internC2` (the image at the present base). -/
theorem intern_litsC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    LitEq st st' := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact LitEq.refl _
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

end ConLecheX86.F2.Prove.F5c.CtAt.Facts
