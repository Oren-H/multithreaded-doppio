import ConLecheX86.Prove.F0.LayoutSpec
import X86WP.Loop.Cuts
import X86WP.Loop.Tactic
import ConLecheX86Text.Checker3C16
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

def C_PROMO_Z : Nat := 33554432

/-- `C_SCR_MARK_CAP`: the most scratch words before a flush mark (2^40; never the bound in
a real map, a test aid for a layout variant that makes every input flush). -/
def C_SCR_MARK_CAP : Nat := 1099511627776

end R0CAP16

/-! ## 2. The two values the step computes -/

/-- The first handle of the scratch tier: the arena top at the call plus the promotion zone
(`leaq 33554432(%rax), %rcx`). -/
def scrBase (P : Nat) : Nat := P + R0CAP16.C_PROMO_Z

/-- The flush mark: three quarters of the scratch tier `[scrBase P, A)`, capped by `C_SCR_MARK_CAP`
(`subq`/`shrq $2`/`subq`, then `cmpq`/`cmovaq`, then `addq %rcx, %r8`). -/
def scrMark (P A : Nat) : Nat :=
  scrBase P + min ((A - scrBase P) - (A - scrBase P) / 4) R0CAP16.C_SCR_MARK_CAP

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

/-- The same six words at a return: unchanged in the full map, the new tiering in the small map. (The third
case, `A < scrBase P` in the small map, does not return: it is the contract's end.) -/
def outWords (x : Args) : List (Nat × BitVec 64) :=
  if x.small = 0 then inWords x
  else
    [(S_ARENA_TOP, nb (scrBase x.P)), (S_ARENA_LIMIT, nb x.A), (S_PROMO_TOP, nb x.P),
      (S_PROMO_LIMIT, nb (scrBase x.P)), (S_SCR_BASE, nb (scrBase x.P)),
      (S_SCR_MARK, nb (scrMark x.P x.A))]

/-- **The contract of `cap_tiers`** (reservation 0: a leaf, no push). pre: the two words it reads and the six it
may write (any old values, the arena top `P`), at `S = r14`. A return: the two read words unchanged and the six
at `outWords` -- unchanged when `S_SMALL` = 0, the new tiering otherwise -- with `rbx rbp r12 r13 r14 r15 rsp`
as at the call and nothing else written; it returns in the full map and whenever the
promotion zone fits (`res`). An end: the jump to `cl_exhausted` when the zone does not fit, in the one give-up
form (`GiveUpAt`) with `rsp` as at the call. acc: the state block is writable (`RdOK.of_wr` gives the three
reads). -/
def capTiersC [XHost] : Contract Args where
  pre x t := reads t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (inWords x)
  args x _ := x.small < 2 ^ 64 ∧ x.P ≤ x.A ∧ x.A ≤ C_ARENA_WORDS
  post x t _ := reads t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (outWords x)
  res x _ _ := x.small = 0 ∨ scrBase x.P ≤ x.A
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    x.small ≠ 0 ∧ x.A < scrBase x.P ∧ s.regs.rsp = t.regs.rsp
  acc _ t := WrOK t.regs.r14.toBitVec S_SIZE

def CapTiersMeets [XHost] : Prop := capTiersC.Meets 0 (Kraken.Labels.label! "cap_tiers")

/-! ## 4. What the caller reads off the contract -/

/-- In the full map the step is the identity on the six words, and it always returns: `cl_check` needs no case
split on its side. -/
theorem outWords_full (x : Args) (h : x.small = 0) : outWords x = inWords x := by
  simp [outWords, h]

section Region

variable [XHost]

end Region

section Proof

variable [XHost]

end Proof

end ConLecheX86.Prove.Cap
