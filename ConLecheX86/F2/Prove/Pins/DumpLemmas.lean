import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Pins.Dump

/-- An intern keeps the declaration words and the two literal flags. -/
theorem intern_decl {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

end ConLecheX86.F2.Prove.Pins.Dump
