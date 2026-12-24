import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.Prove.F10.FrMainC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes runBytes_lits)

open ConLecheX86.Prove.F10.FrMain (preA preLenA)
open ConLecheX86.F2.Compose.Value (preIdx preWordCount preLen)

namespace ConLecheX86.F2.Tables.FrPre

/-- The one-directive run after `fr_main__prelude_len`. -/
def lenLits : List (Nat × Int64) := [(8, Int64.ofNat preLen)]

/-- **Step 2**: its bytes are the word's bytes. -/
theorem len_bytes : lenLits.flatMap litBytes = unpack64 (BitVec.ofNat 64 preLen) := by
  decide +kernel

variable [XHost]

end ConLecheX86.F2.Tables.FrPre
