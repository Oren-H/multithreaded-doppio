import ConLecheX86.Prove.F10.HoistSpec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.Hoist

/-! ## The stacks -/

/-! ## The carve -/

/-- The bytes of a u32 cell list. -/
def u32Bytes (vs : List (BitVec 32)) : List (BitVec 8) := vs.flatMap unpack32

theorem u32Bytes_length (vs : List (BitVec 32)) : (u32Bytes vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [u32Bytes, List.flatMap_cons, List.length_append, unpack32_length] at ih ⊢
    rw [ih, List.length_cons]; omega

end ConLecheX86.Prove.F10.Hoist
