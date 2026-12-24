import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Int2
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.F2.Pilot

/-! ## The carry through `incq` and `decq` -/

theorem inc_cf {w : Width} (a : w.type) (cf : Bool) : (X86WP.Flags.inc a cf).cf = cf := by
  simp only [X86WP.Flags.inc, StatusFlags.from_result]

theorem dec_cf {w : Width} (a : w.type) (cf : Bool) : (X86WP.Flags.dec a cf).cf = cf := by
  simp only [X86WP.Flags.dec, StatusFlags.from_result]

theorem c_dec {w : Width} (a : w.type) (cf : Bool) : CondCode.interp .c (X86WP.Flags.dec a cf) = cf := by
  simp only [CondCode.interp, dec_cf]

theorem nc_dec {w : Width} (a : w.type) (cf : Bool) : CondCode.interp .nc (X86WP.Flags.dec a cf) = !cf := by
  simp only [CondCode.interp, dec_cf]

/-! ## Four cells of an array -/

theorem add16 (a : BitVec 64) : a + 8#64 + 8#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
theorem add24 (a : BitVec 64) : a + 16#64 + 8#64 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
theorem add32 (a : BitVec 64) : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl

theorem drop_cons (ws : List (BitVec 64)) {i : Nat} (h : i < ws.length) : ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- An owned word array around the four cells at `j`. -/
theorem words_four (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat + 4 ≤ ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄ ws.getD (j.toNat + 1) 0#64) ∗
        ((a + j * 8#64 + 16#64) ↦₆₄ ws.getD (j.toNat + 2) 0#64) ∗ ((a + j * 8#64 + 24#64) ↦₆₄ ws.getD (j.toNat + 3) 0#64) ∗
        ((a + j * 8#64 + 32#64) ↦₆₄* ws.drop (j.toNat + 4)) := by
  rw [ConLecheX86.WordArrays.words_splitB a j ws (by omega), drop_cons ws (i := j.toNat + 1) (by omega), pointsToWords64_cons,
    drop_cons ws (i := j.toNat + 1 + 1) (by omega), pointsToWords64_cons, drop_cons ws (i := j.toNat + 1 + 1 + 1) (by omega), pointsToWords64_cons, add16, add24, add32]

/-- A read-only word array around the four cells at `j`. -/
theorem wordsRO_four (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat + 4 ≤ ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ᵣ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄ᵣ ws.getD (j.toNat + 1) 0#64) ∗
        ((a + j * 8#64 + 16#64) ↦₆₄ᵣ ws.getD (j.toNat + 2) 0#64) ∗ ((a + j * 8#64 + 24#64) ↦₆₄ᵣ ws.getD (j.toNat + 3) 0#64) ∗
        ((a + j * 8#64 + 32#64) ↦₆₄ᵣ* ws.drop (j.toNat + 4)) := by
  rw [ConLecheX86.WordArrays.wordsRO_splitB a j ws (by omega), drop_cons ws (i := j.toNat + 1) (by omega), pointsToWords64RO_cons,
    drop_cons ws (i := j.toNat + 1 + 1) (by omega), pointsToWords64RO_cons, drop_cons ws (i := j.toNat + 1 + 1 + 1) (by omega), pointsToWords64RO_cons, add16, add24, add32]

/-! ## The out buffer, four words written -/

variable {W o : List (BitVec 64)} {i : Nat} {v0 v1 v2 v3 : BitVec 64}

theorem four_take (hW : W.length = i) : ((W ++ [v0, v1, v2, v3]) ++ o.drop (i + 4)).take i = W := by
  rw [List.append_assoc]; exact List.take_left' hW

theorem four_drop (hW : W.length = i) : ((W ++ [v0, v1, v2, v3]) ++ o.drop (i + 4)).drop (i + 4) = o.drop (i + 4) :=
  List.drop_left' (by simp [hW])

theorem four_get (hW : W.length = i) :
    ((W ++ [v0, v1, v2, v3]) ++ o.drop (i + 4)).getD i 0#64 = v0 ∧ ((W ++ [v0, v1, v2, v3]) ++ o.drop (i + 4)).getD (i + 1) 0#64 = v1 ∧
    ((W ++ [v0, v1, v2, v3]) ++ o.drop (i + 4)).getD (i + 2) 0#64 = v2 ∧ ((W ++ [v0, v1, v2, v3]) ++ o.drop (i + 4)).getD (i + 3) 0#64 = v3 := by
  subst hW
  simp [List.getD_eq_getElem?_getD, List.append_assoc]

theorem old_drop4 (hW : W.length = i) : (W ++ o.drop i).drop (i + 4) = o.drop (i + 4) := by
  subst hW; simp [List.drop_append, List.drop_drop]

end ConLecheX86.F2.Pilot
