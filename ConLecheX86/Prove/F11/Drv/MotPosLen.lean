import ConLecheX86.Prove.F11.DreadRecords

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

/-- The cons step of `motPosOf`: position 0 when the head is a motive, then the tail's positions shifted by one. -/
theorem motPosOf_cons (x : ClassSlot) (xs : List ClassSlot) :
    Dread.motPosOf (x :: xs) =
      (match x with | .motive _ => [0] | .minor _ _ _ => []) ++ (Dread.motPosOf xs).map Nat.succ := by
  unfold Dread.motPosOf
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases x <;> simp [Function.comp_def]

/-- The cons steps of `ClassRead.classes`. -/
theorem classes_cons_motive (k : ClassKey) (xs : List ClassSlot) :
    ClassRead.classes (.motive k :: xs) = k :: ClassRead.classes xs := rfl

theorem classes_cons_minor (c : Nat) (cn : Handle) (ihs : List (Nat × Nat)) (xs : List ClassSlot) :
    ClassRead.classes (.minor c cn ihs :: xs) = ClassRead.classes xs := rfl

/-- The motive positions are as many as the classes. -/
theorem motPosOf_length_classes (sls : List ClassSlot) :
    (ConLecheX86.Prove.F11.Dread.motPosOf sls).length = (ClassRead.classes sls).length := by
  induction sls with
  | nil => rfl
  | cons x xs ih =>
    rw [motPosOf_cons]
    cases x with
    | motive k => rw [classes_cons_motive]; simp [ih]
    | minor c cn ihs => rw [classes_cons_minor]; simp [ih]

end ConLecheX86.Prove.F11.Drv.Pass
