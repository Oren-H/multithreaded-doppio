import ConLecheX86.Prove.F11.Iota.PartsOfCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32)

variable (T : TierI)

section Room

/-- **The allocated block is the cells and the padding**: `ib_alloc`'s `round8 (4 n)` bytes at `b` are the `4 n`
bytes `spine_fill` writes and the `round8 (4 n) - 4 n` bytes after them. -/
theorem alloc_split (b : BitVec 64) (n : Nat) (hn : round8 (4 * n) ≤ 2 ^ 64) :
    memRegion b (round8 (4 * n)) =
      memRegion b (4 * n) ∗ memRegion (b + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) := by
  have hge := round8_ge (4 * n)
  have h := memRegion_split b (4 * n) (round8 (4 * n) - 4 * n) (by omega)
  rw [show 4 * n + (round8 (4 * n) - 4 * n) = round8 (4 * n) by omega] at h
  exact h

end Room

end ConLecheX86.Prove.F11.Iota.PartsOf
