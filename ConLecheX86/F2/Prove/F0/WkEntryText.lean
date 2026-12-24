import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.F0.WkEntry

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Prove.F0.WkEntry

theorem head_eq : ConLecheX86.Text.Version37.fn.walk_deep = code ++ ConLecheX86.Text.Version37.fn.walk_deep.drop code.length := by rfl

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

theorem wk_entry_placed : ∃ k, XInfixAt code k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_deep
  rw [head_eq] at h
  exact ⟨_, h.append_left⟩

end ConLecheX86.F2.Prove.F0.WkEntry
