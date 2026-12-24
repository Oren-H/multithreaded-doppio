import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.F0.EntryLayoutX
import ConLecheX86.F2.Prove.Kept.ZeroRules
import ConLecheX86.F2.Again.Restart.ZeroAgainCode
import ConLecheX86.F2.Prove.Env.OvlEnds

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Prove.Kept.X2Ends

set_option maxRecDepth 8192 in
theorem ends_eq_text : ConLecheX86.Text.Version37.fn.x2_ends =
    ConLecheX86.F2.Prove.F0.EntryLayoutX.code ++ ConLecheX86.F2.Prove.Kept.SecondX.codeRules ++ ConLecheX86.F2.Again.Restart.zaCode ++ ConLecheX86.F2.Prove.Env.Ends.codePush ++
      ConLecheX86.F2.Prove.Env.Ends.codePop := by rfl

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

theorem ends_placed : ∃ k, XInfixAt (ConLecheX86.F2.Prove.F0.EntryLayoutX.code ++ ConLecheX86.F2.Prove.Kept.SecondX.codeRules ++ ConLecheX86.F2.Again.Restart.zaCode ++
    ConLecheX86.F2.Prove.Env.Ends.codePush ++ ConLecheX86.F2.Prove.Env.Ends.codePop) k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  rw [ends_eq_text] at h
  exact ⟨_, h⟩

theorem entry_layout_x_placed : ∃ k, XInfixAt ConLecheX86.F2.Prove.F0.EntryLayoutX.code k := by
  obtain ⟨_, h⟩ := ends_placed (ro := ro)
  exact ⟨_, h.append_left.append_left.append_left.append_left⟩

end ConLecheX86.F2.Prove.Kept.X2Ends
