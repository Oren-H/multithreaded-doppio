import ConLecheX86.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpCall
import ConLecheX86.Prove.F9.LpOut

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

/-- The area words outside the 16-byte slot at byte `J`. -/
def MarkRest (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) : SepProp :=
  (a ↦₆₄* ws.take (J / 8)) ∗ ((a + BitVec.ofNat 64 J + 16#64) ↦₆₄* ws.drop (J / 8 + 2))

private theorem drop_cons' {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem slot_split2 (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0)
    (hJ : J / 8 + 1 < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 J) ↦₆₄ ws.getD (J / 8) 0#64) ∗
      (((a + BitVec.ofNat 64 J + 8#64) ↦₆₄ ws.getD (J / 8 + 1) 0#64) ∗ MarkRest a ws J) := by
  rw [words_cell a ws (J / 8) (by omega)]
  have e8 : 8 * (J / 8) = J := by omega
  rw [e8, drop_cons' (show J / 8 + 1 < ws.length from hJ), pointsToWords64_cons]
  have e16 : a + BitVec.ofNat 64 J + 8#64 + 8#64 = a + BitVec.ofNat 64 J + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e16, show J / 8 + 1 + 1 = J / 8 + 2 by omega]
  unfold MarkRest
  congr 1
  rw [sepConj_left_comm]

variable [XHost]

end ConLecheX86.Prove.F9.Lp
