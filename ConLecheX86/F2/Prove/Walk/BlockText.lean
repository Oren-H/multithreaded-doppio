import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.AbsGnCode
import ConLecheX86.F2.Prove.Walk.AbsGnHCode
import ConLecheX86.F2.Prove.Walk.BwClear

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192 in
theorem block_text : ConLecheX86.Text.Version37.fn.block_keep = AbsGnCode.code_gn ++ AbsGnHCode.code_gnh ++ Wn.Key.code_bw_clear := by
  rfl

theorem gn_infix : AbsGnCode.code_gn <:+: ConLecheX86.Text.Version37.fn.block_keep :=
  ⟨[], AbsGnHCode.code_gnh ++ Wn.Key.code_bw_clear, by rw [List.nil_append, ← List.append_assoc]; exact block_text.symm⟩

theorem gnh_infix : AbsGnHCode.code_gnh <:+: ConLecheX86.Text.Version37.fn.block_keep :=
  ⟨AbsGnCode.code_gn, Wn.Key.code_bw_clear, block_text.symm⟩

theorem bw_infix : Wn.Key.code_bw_clear <:+: ConLecheX86.Text.Version37.fn.block_keep :=
  ⟨AbsGnCode.code_gn ++ AbsGnHCode.code_gnh, [], by rw [List.append_nil]; exact block_text.symm⟩

end ConLecheX86.F2.Prove.Walk
