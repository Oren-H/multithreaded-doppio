import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86Text.Version30

open Kraken.X64

namespace ConLecheX86.F2.Compose.Value

open Kraken.X64.Parser
open ConLecheX86.Compose.Value (quadVal quadBytes)

theorem rodata_preIdx :
    ConLecheX86.Text.Version30.rodata[preIdx]? = some (.label "fr_main__prelude_text") := by
  decide +kernel

theorem rodata_preLen :
    ConLecheX86.Text.Version30.rodata[preIdx - 2]? = some (.label "fr_main__prelude_len") ∧
    ConLecheX86.Text.Version30.rodata[preIdx - 1]? = some (.word 8 (.int64 (Int64.ofNat preLen))) := by
  decide +kernel

/-- The 1,127 directives after the label. -/
def preDirs : Program := (ConLecheX86.Text.Version30.rodata.drop (preIdx + 1)).take preWordCount

/-- The prelude's words, as the text holds them. -/
def preWords : List Int64 := preDirs.filterMap quadVal

/-- **The prelude's bytes at the cut**: the first `preLen` bytes of the words at `fr_main__prelude_text`. -/
def prelude3 : List (BitVec 8) := (preWords.flatMap quadBytes).take preLen

theorem prelude3_length : prelude3.length = preLen := by
  decide +kernel

theorem prelude3_lt : prelude3.length < 2 ^ 64 := by
  rw [prelude3_length]; decide

end ConLecheX86.F2.Compose.Value
