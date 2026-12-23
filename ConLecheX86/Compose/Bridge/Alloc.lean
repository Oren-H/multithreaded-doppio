import ConLecheX86.Prove.F11.G2.Forms
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge

/-- `round8 n` is at most a multiple of 8 that is at least `n`. -/
theorem round8_le {n L : Nat} (h : n ≤ L) (hL : L % 8 = 0) : round8 n ≤ L := by
  unfold round8; omega

/-- `round8 n` is a multiple of 8. -/
theorem round8_mod (n : Nat) : round8 n % 8 = 0 := by
  unfold round8; omega

end ConLecheX86.Compose.Bridge
