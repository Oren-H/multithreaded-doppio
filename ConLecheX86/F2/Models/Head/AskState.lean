module

public import ConLecheX86.F2.Models.Head.Area

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Model

namespace Area

/-- The node that the slot `i` holds, or that its record has been built to; `0`: neither. -/
def nodeOf (A : Area) (i : Nat) : Handle := if A.h i = 0 then A.rh (A.p i) else A.h i

/-- The slot `i` holds that node. -/
def fillNode (A : Area) (i : Nat) : Area := if A.h i = 0 then A.setH i (A.rh (A.p i)) else A

/-- The first words of `n` slots from `i` up. -/
def nodesUp (A : Area) (i n : Nat) : List Handle := (List.range n).map fun k => A.h (i + k)

end Area

/-- The hash's multiplier. -/
def askMul : BitVec 64 := 11400714819323198485#64

/-- **The hash of a state** from `x` on, over the slots `a + k - 1, .., a`, and what it leaves in them; `none`: an argument is no node yet, or may not resolve. -/
def askHash (st : Store) (A : Area) (a : Nat) : Nat → BitVec 64 → Area × Option (BitVec 64)
  | 0, x => (A, some x)
  | k + 1, x =>
    if A.nodeOf (a + k) = 0 then (A, none)
    else if st.resBit (A.nodeOf (a + k)) then askHash st (A.fillNode (a + k)) a k ((x + BitVec.ofNat 64 (A.nodeOf (a + k))) * askMul)
    else (A.fillNode (a + k), none)

/-- The state is left out: 16 bits of its hash, times the steps of the round behind it (`c` are left of 4,096), above 2,097,152. -/
def askFar (x : BitVec 64) (c : Nat) : Bool := decide (2097152 < x.toNat / 2 ^ 24 % 2 ^ 16 * (4096 - c))

/-- The number of its place. -/
def askPlace (x : BitVec 64) : Nat := x.toNat / 2 ^ 45

theorem askPlace_lt (x : BitVec 64) : askPlace x < 524288 := by unfold askPlace; have := x.isLt; omega

end ConLecheX86.Link.Head
