import ConLecheX86.M1.Layout
import ConLecheX86.M3k.Model
import ConLecheX86.Prove.F0.LayoutMap

open ConLecheX86.Model.Layout
open ConLecheX86.Model (RState Store clog2 sideLogOf xLogOf pairLogOf localLogOf)

namespace ConLecheX86.Prove.F0.LayoutMap

/-- T10 / T12 size at the largest log `mx`: `clamp (clog2 (inLen >>> C_SIDE_DIVLOG)) C_SIDE_MINLOG mx`. -/
def sideLogAt (mx inLen : Nat) : Nat := max C_SIDE_MINLOG (min mx (clog2 (inLen >>> C_SIDE_DIVLOG)))

/-- XMAP capacity at the largest log `mx`: `clamp (clog2 (inLen >>> C_XMAP_DIVLOG)) C_XMAP_MINLOG mx`. -/
def xLogAt (mx inLen : Nat) : Nat := max C_XMAP_MINLOG (min mx (clog2 (inLen >>> C_XMAP_DIVLOG)))

/-- PAIR sets at the largest log `mx`: `clamp (clog2 (inLen >>> C_PAIR_DIVLOG)) C_PAIR_MINLOG mx`. -/
def pairLogAt (mx inLen : Nat) : Nat := max C_PAIR_MINLOG (min mx (clog2 (inLen >>> C_PAIR_DIVLOG)))

/-- The three maxLogs are at least the MINLOG rows, in both maps. -/
structure LMap.LogsOK (M : LMap) : Prop where
  side : C_SIDE_MINLOG ≤ M.sideMaxLog
  xmap : C_XMAP_MINLOG ≤ M.xmapMaxLog
  pair : C_PAIR_MINLOG ≤ M.pairMaxLog

section
variable {M : LMap} (h : M.LogsOK) (st : Store) (inLen : Nat)
include h

end

end ConLecheX86.Prove.F0.LayoutMap

/-! Axiom prints: bare in this commit; guarded from its build. -/
