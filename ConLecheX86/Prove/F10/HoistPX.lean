import ConLecheX86.Prove.F10.HoistCuts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.Hoist

/-! ## The generation count -/

/-! ## The op names -/

/-! ## H3's prefixes -/

/-! ## The frame's words -/

variable [XHost]

/-- A word list is an owned region of its bytes. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [pointsToWords64_eq_pointsToBytes, ← unpackL_length]
  exact pointsToBytes_memRegion a (unpackL ws)

end ConLecheX86.Prove.F10.Hoist
