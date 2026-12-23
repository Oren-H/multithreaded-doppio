import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.StreamClosed

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.CbcM

open ConLecheX86.Prove.F11

/-! ## `mapM`, one element at a time -/

def MDone {α β : Type} (f : α → RM β) (l : List α) (σ0 : RState) (i : Nat) (out : List β) (σi : RState) :
    Prop :=
  ∀ v σ', (l.drop i).mapM f σi = .ok (v, σ') → l.mapM f σ0 = .ok (out ++ v, σ')

theorem MDone.zero {α β : Type} (f : α → RM β) (l : List α) (σ0 : RState) : MDone f l σ0 0 [] σ0 := by
  intro v σ' h; simpa using h

theorem MDone.step {α β : Type} {f : α → RM β} {l : List α} {σ0 σi σj : RState} {i : Nat}
    {out : List β} {b : β} (hi : i < l.length) (hd : MDone f l σ0 i out σi)
    (hc : f l[i] σi = .ok (b, σj)) : MDone f l σ0 (i + 1) (out ++ [b]) σj := by
  intro v σ' h
  have e : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h2 : (l.drop i).mapM f σi = .ok (b :: v, σ') := by
    rw [e, List.mapM_cons]
    show (do let p ← f l[i] σi; _) = _
    rw [hc]
    show (do let p ← (l.drop (i + 1)).mapM f σj; _) = _
    rw [h]; rfl
  rw [hd _ _ h2, List.append_assoc]; rfl

theorem MDone.last {α β : Type} {f : α → RM β} {l : List α} {σ0 σn : RState} {out : List β}
    (hd : MDone f l σ0 l.length out σn) : l.mapM f σ0 = .ok (out, σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-! ## `allM`, short-circuiting -/

def ADone {α : Type} (f : α → RM Bool) (l : List α) (σ0 : RState) (i : Nat) (σi : RState) : Prop :=
  ∀ b σ', (l.drop i).allM f σi = .ok (b, σ') → l.allM f σ0 = .ok (b, σ')

theorem ADone.zero {α : Type} (f : α → RM Bool) (l : List α) (σ0 : RState) : ADone f l σ0 0 σ0 := by
  intro b σ' h; simpa using h

/-- One element that answered `true`. -/
theorem ADone.step {α : Type} {f : α → RM Bool} {l : List α} {σ0 σi σj : RState} {i : Nat}
    (hi : i < l.length) (hd : ADone f l σ0 i σi) (hc : f l[i] σi = .ok (true, σj)) :
    ADone f l σ0 (i + 1) σj := by
  intro b σ' h
  have e : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  refine hd b σ' ?_
  rw [e, List.allM_cons]
  show (do let p ← f l[i] σi; _) = _
  rw [hc]
  exact h

/-- All elements answered `true`. -/
theorem ADone.last {α : Type} {f : α → RM Bool} {l : List α} {σ0 σn : RState}
    (hd : ADone f l σ0 l.length σn) : l.allM f σ0 = .ok (true, σn) := by
  refine hd true σn ?_
  rw [List.drop_length]
  rfl

/-! ## The classes of the slots done -/

/-- The key a slot contributes to `ClassRead.classes`. -/
def slotKey : ClassSlot → List ClassKey
  | .motive k => [k]
  | .minor _ _ _ => []

theorem classes_take_succ (sls : List ClassSlot) {s : Nat} (hs : s < sls.length) :
    ClassRead.classes (sls.take (s + 1)) = ClassRead.classes (sls.take s) ++ slotKey sls[s] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hs]
  show ClassRead.classes (sls.take s ++ [sls[s]]) = _
  unfold ClassRead.classes
  rw [List.filterMap_append]
  congr 1
  cases sls[s] <;> rfl

/-! ## The one-class-per-member check -/

/-- The count of the majors whose member is `t`. -/
def countMem (ms : List TargetMajor) (t : Nat) : Nat := (ms.filter (·.member == some t)).length

theorem countMem_take_succ (ms : List TargetMajor) {i : Nat} (hi : i < ms.length) (t : Nat) :
    countMem (ms.take (i + 1)) t =
      countMem (ms.take i) t + (if (ms[i]).member = some t then 1 else 0) := by
  unfold countMem
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  show ((ms.take i ++ [ms[i]]).filter _).length = _
  rw [List.filter_append, List.length_append]
  congr 1
  by_cases h : (ms[i]).member = some t
  · simp [h]
  · simp [h]

theorem range_all_iff (k : Nat) (P : Nat → Bool) :
    ((List.range k).all P = true) ↔ ∀ t, t < k → P t = true := by
  constructor
  · intro h t ht
    exact List.all_eq_true.mp h t (List.mem_range.mpr ht)
  · intro h
    refine List.all_eq_true.mpr fun t ht => h t (List.mem_range.mp ht)

/-- The member check of the text (`countMem ms t = 1` for every `t < k`) is the model's test. -/
theorem member_check_iff (ms : List TargetMajor) (k : Nat) :
    ((List.range k).all (fun t => (ms.filter (·.member == some t)).length == 1) = true) ↔
      ∀ t, t < k → countMem ms t = 1 := by
  rw [range_all_iff]
  constructor
  · intro h t ht; have := h t ht; simpa [countMem] using this
  · intro h t ht; have := h t ht; simpa [countMem] using this

end ConLecheX86.Prove.F11.G4.Part144.CbcM
