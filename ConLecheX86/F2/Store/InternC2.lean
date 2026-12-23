import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Store.TiledS2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

open ConLecheX86.Link

theorem genVar_eq_chunk2 (v : Node) : genVar v = v.chunk2 := by
  rcases v with (w|w|us|w|x)
  · cases w <;> rfl
  all_goals rfl
