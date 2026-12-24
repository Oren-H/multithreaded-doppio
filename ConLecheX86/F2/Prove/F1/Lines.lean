import ConLecheX86.M5.Parse
import ConLeche.Verify.Scan.Proof.Line
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.F2.Prove.F1.Lines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1
open_if_ns ConLecheX86.Prove.F1.Lines

/-! ## Definitions -/

noncomputable def lineStep (room : Room) (p : PState) (l : List UInt8) : Except Exit PState :=
  match lineRecord l with
  | some r => applyLineMF2 room p r 1
  | none => .error .exhausted

/-- The stream's first line (the header). -/
noncomputable def headStep (room : Room) (p : PState) (l : List UInt8) : Except Exit PState :=
  match lineRecord l with
  | some r => applyLineMF2 room p r 0
  | none => .error .exhausted

/-- Lines that are not the stream's first, in order. -/
noncomputable def linesM (room : Room) : PState → List (List UInt8) → Except Exit PState
  | p, [] => .ok p
  | p, l :: ls => match lineStep room p l with
    | .ok p' => linesM room p' ls
    | .error e => .error e

/-- A whole stream's lines: the header first. -/
noncomputable def streamM (room : Room) (p : PState) : List (List UInt8) → Except Exit PState
  | [] => .ok p
  | l :: ls => match headStep room p l with
    | .ok p' => linesM room p' ls
    | .error e => .error e

/-! ## The reader -/

/-! ## One line, the folds -/

/-- Every line number but `0` is read the same way. -/
theorem applyLineM_succ (room : Room) (p : PState) (r : LineRec) {n : Nat} (hn : n ≠ 0) :
    applyLineMF2 room p r n = applyLineMF2 room p r 1 := by
  have h1 : (n == 0) = false := by simpa using hn
  unfold applyLineMF2
  rw [h1]
  rfl

@[simp] theorem linesM_nil (room : Room) (p : PState) : linesM room p [] = .ok p := rfl

@[simp] theorem linesM_cons (room : Room) (p : PState) (l : List UInt8) (ls : List (List UInt8)) :
    linesM room p (l :: ls) =
      (match lineStep room p l with
        | .ok p' => linesM room p' ls
        | .error e => .error e) := rfl

@[simp] theorem streamM_nil (room : Room) (p : PState) : streamM room p [] = .ok p := rfl

@[simp] theorem streamM_cons (room : Room) (p : PState) (l : List UInt8) (ls : List (List UInt8)) :
    streamM room p (l :: ls) =
      (match headStep room p l with
        | .ok p' => linesM room p' ls
        | .error e => .error e) := rfl

/-- **The fold over lines splits at any point.** -/
theorem linesM_append (room : Room) (p : PState) (ls₁ ls₂ : List (List UInt8)) :
    linesM room p (ls₁ ++ ls₂) =
      (match linesM room p ls₁ with
        | .ok p' => linesM room p' ls₂
        | .error e => .error e) := by
  induction ls₁ generalizing p with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.cons_append, linesM_cons]
    cases lineStep room p l with
    | ok p' => exact ih p'
    | error e => rfl

/-! ## `splitLines` and `enc` -/

/-! ## The link: `loopM` with the specification's reader is the fold over the buffer's lines -/

end ConLecheX86.F2.Prove.F1.Lines
