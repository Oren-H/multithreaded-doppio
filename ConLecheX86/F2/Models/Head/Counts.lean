module

public import ConLecheX86.F2.Models.Head.Machine

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Model

/-- The place of the constant `c`: bits 16 to 28 of its product with the hash's factor. -/
def cntIx (c : Handle) : Nat := c * 18446744072069020081 % 2 ^ 64 / 2 ^ 16 % 8192

/-- The word of a constant that has been entered `n` times. -/
def cntW (c n : Nat) : BitVec 64 := BitVec.ofNat 64 (n * 4294967296 + c)

/-- **The question.** -/
def askRawM (c : Handle) : RM Bool := do
  let σ ← get
  let w := σ.hm.counts.getD (cntIx c) 0#64
  let put (n : Nat) : RM Bool := do
    set { σ with hm := { σ.hm with counts := σ.hm.counts.set (cntIx c) (cntW c n) } }
    pure true
  if w.toNat % 2 ^ 32 = c then
    if w.toNat / 2 ^ 32 < 3 then put (w.toNat / 2 ^ 32 + 1) else pure false
  else put 1

end ConLecheX86.Link.Head
