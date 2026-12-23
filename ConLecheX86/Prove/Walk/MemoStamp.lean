import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

namespace ConLecheX86.Prove.Walk

/-- **A put with a stamp at most the generation** keeps every stamp at most the generation. -/
theorem stamps_put_le {gen g : BitVec 32} {ws : List (BitVec 64)} (hs : StampsLe gen ws) (hg : g.toNat ≤ gen.toNat)
    (j : Nat) (hj : 2 * j + 1 < ws.length) (key : BitVec 64) (res : BitVec 32) :
    StampsLe gen (wPut ws j key g res) := by
  intro j' hj'
  by_cases e : j' = j
  · subst e; rw [wGen_wPut_same _ _ _ _ _ hj]; exact hg
  · rw [wGen_wPut_ne _ _ _ _ e]; exact hs j' hj'

end ConLecheX86.Prove.Walk
