import ConLecheX86Text.PinData_7dff9c53
import ConLecheX86Text.F2
import ConLecheX86Text.Version26
import ConLecheX86.Check.Statement2

open Kraken.X64

namespace ConLecheX86.F2.Roots.TieRodata

open ConLecheX86.Check (isInstrDir)

set_option maxRecDepth 1000000 in
/-- The text's own tables are 5526 directives. -/
theorem own_length : ConLecheX86.Text.Version26.rodataOwn.length = 5526 := by decide +kernel

/-- The read-only list holds at least the text's own tables. -/
theorem length_f2 : 5526 ≤ ConLecheX86.Text.Version26.rodata.length := by
  show 5526 ≤ (ConLecheX86.Text.Version26.rodataOwn ++ (ConLecheX86.Text.Version26.rodataPad ++ ConLecheX86.Text.PinData_7dff9c53.body)).length
  rw [List.length_append, own_length]
  omega

set_option maxRecDepth 1000000 in
/-- **The read-only list holds no instruction.** -/
theorem rodata_data_f2 : ∀ d ∈ ConLecheX86.Text.Version26.rodata, isInstrDir d = false := by
  have h : (ConLecheX86.Text.Version26.rodataOwn ++ ConLecheX86.Text.Version26.rodataPad).all (fun d => !isInstrDir d) = true := by decide +kernel
  intro d hd
  rcases List.mem_append.mp (show d ∈ ConLecheX86.Text.Version26.rodataOwn ++ (ConLecheX86.Text.Version26.rodataPad ++ ConLecheX86.Text.PinData_7dff9c53.body) from hd) with hd | hd
  · simpa using List.all_eq_true.mp h d (List.mem_append_left _ hd)
  · rcases List.mem_append.mp hd with hd | hd
    · simpa using List.all_eq_true.mp h d (List.mem_append_right _ hd)
    · exact ConLecheX86.Text.PinData_7dff9c53.closed.noInstr d hd

end ConLecheX86.F2.Roots.TieRodata
