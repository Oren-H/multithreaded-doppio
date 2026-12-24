import ConLecheX86.Prove.F0.LayoutSpec
import X86WP.Loop.Cuts
import X86WP.Loop.Tactic
import ConLecheX86.Compose.Placed3.Base

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt nb)

namespace ConLecheX86.Prove.Cap

namespace R0CAP16

/-- `S_SMALL`: 1 iff `entry_layout` laid out the small map, 0 = the full map. -/
def S_SMALL : Nat := 2184

/-- `S_ARENA_END`: `A`, the arena's words in the chosen map; the arena is handles
`[0, A)`. -/
def S_ARENA_END : Nat := 2192

end R0CAP16

/-! ## 2. The two values the step computes -/

/-! ## 3. The contract -/

/-- The ghost values of the call: the small-map flag, the arena top `P` and the arena's words `A` as the three
words it reads hold them, and the old values of the five other words it may write. -/
structure Args where
  /-- `[S + S_SMALL]` at the call. -/
  small : Nat
  /-- `[S + S_ARENA_TOP]` at the call: the first handle above everything the parse, the prelude and `bi_init`
  made. -/
  P : Nat
  /-- `[S + S_ARENA_END]`: the arena's words in the chosen map. -/
  A : Nat
  /-- The old values of the five words besides the arena top. -/
  old : Nat → BitVec 64

/-- The two words it reads and does not write. -/
def reads (S : BitVec 64) (x : Args) : SepProp :=
  ((S + BitVec.ofNat 64 R0CAP16.S_SMALL) ↦₆₄ nb x.small) ∗ ((S + BitVec.ofNat 64 R0CAP16.S_ARENA_END) ↦₆₄ nb x.A)

/-- The six words it may write, with their values at the call. -/
def inWords (x : Args) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb x.P), (S_ARENA_LIMIT, x.old S_ARENA_LIMIT), (S_PROMO_TOP, x.old S_PROMO_TOP),
    (S_PROMO_LIMIT, x.old S_PROMO_LIMIT), (S_SCR_BASE, x.old S_SCR_BASE), (S_SCR_MARK, x.old S_SCR_MARK)]

/-! ## 4. What the caller reads off the contract -/

section Region

variable [XHost]

end Region

section Proof

variable [XHost]

end Proof

end ConLecheX86.Prove.Cap
