module

public import Leap.Bytes.Walk

/-!
# A faster way to check a data word

`step` compares a data directive with the section byte by byte, through the statement's `dirImage`. Nearly all
data directives of the text are words that hold a number (`.quad 7020393216920914555`), and Lean's kernel compares
two numbers much faster than two lists of bytes. `stepFast` compares the word's number with the section's bytes
read as one number; `walkFast` is `walk` with `stepFast`. This file proves that the fast way gives nothing the
slow way does not give (`Holds.of_fast`), so the theorems of `Leap/Bytes/Version5/` may be checked the fast way
and still state `Holds`. Nothing here is a part of what a reader has to trust.
-/

@[expose] public section

namespace Leap.Bytes

open Kraken (Labels label? label!)
open ConLecheX86.Check (dirImage)

theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

theorem word_image_aux (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (i : Int) (x : Nat) (hx : x < 2 ^ 64)
    (hi : i = x ∨ i = (x : Int) - 2 ^ 64) :
    (Int.toBytes n i).map (·.toBitVec) = (leBytes n (x % 256 ^ n)).map (BitVec.ofNat 8) := by
  have e (m : Nat) : (m.toUInt8).toBitVec = BitVec.ofNat 8 m := rfl
  rcases hn with rfl | rfl | rfl | rfl
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    apply congrArg; omega
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    refine ⟨?_, ?_⟩ <;> (apply congrArg; omega)
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply congrArg; omega)
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply congrArg; omega)

/-- **The image of a data word that holds a number**, of 1, 2, 4 or 8 bytes: the low bytes of the number. -/
theorem word_image [Labels] (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (v a : Int64) :
    dirImage (.word n (.int64 v)) a = (leBytes n (v.toBitVec.toNat % 256 ^ n)).map (BitVec.ofNat 8) := by
  have hi : v.toInt = v.toBitVec.toNat ∨ v.toInt = (v.toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]
    split <;> simp
  exact word_image_aux n hn v.toInt _ v.toBitVec.isLt hi

/-- **`step`, with a data word that holds a number compared as a number.** -/
def stepFast [Labels] (s : Section) (o : Nat) : Directive → Option Nat
  | .word n (.int64 v) =>
    if (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ s.num o n = v.toBitVec.toNat % 256 ^ n then some (o + n) else none
  | d => step s o d

/-- `walk` with `stepFast`. -/
def walkFast [Labels] (s : Section) : Nat → Program → Option Nat
  | o, [] => some o
  | o, d :: ds => (stepFast s o d).bind fun o' => walkFast s o' ds

theorem step_of_fast [Labels] {s : Section} {o o' : Nat} {d : Directive} (h : stepFast s o d = some o') :
    step s o d = some o' := by
  unfold stepFast at h
  split at h
  · rename_i n v
    split at h
    · rename_i hc
      have him := word_image n hc.1 v (s.at o)
      simp only [step, him, List.length_map, leBytes_length, Section.bytes, hc.2]
      simpa using h
    · cases h
  · exact h

theorem walk_of_fast [Labels] {s : Section} {o o' : Nat} {ds : Program} (h : walkFast s o ds = some o') :
    walk s o ds = some o' := by
  induction ds generalizing o with
  | nil => exact h
  | cons d ds ih =>
    simp only [walkFast] at h
    cases hs : stepFast s o d with
    | none => simp [hs] at h
    | some o₁ =>
      simp only [hs, Option.bind_some] at h
      simp only [walk, step_of_fast hs, Option.bind_some]
      exact ih h

/-- **What the fast way finds, `Holds`.** -/
theorem Holds.of_fast {L : Labels} {s : Section} {o o' : Nat} {ds : Program}
    (h : @walkFast L s o ds = some o') : Holds L s o ds o' :=
  walk_of_fast h

end Leap.Bytes
