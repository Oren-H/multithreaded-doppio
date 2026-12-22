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

/-- The same, for a whole stream. -/
theorem streamM_append (room : Room) (p : PState) (ls₁ ls₂ : List (List UInt8)) (h : ls₁ ≠ []) :
    streamM room p (ls₁ ++ ls₂) =
      (match streamM room p ls₁ with
        | .ok p' => linesM room p' ls₂
        | .error e => .error e) := by
  cases ls₁ with
  | nil => exact absurd rfl h
  | cons l ls =>
    simp only [List.cons_append, streamM_cons]
    cases headStep room p l with
    | ok p' => exact linesM_append room p' ls ls₂
    | error e => rfl

/-! ## `splitLines` and `enc` -/

/-! ## The link: `loopM` with the specification's reader is the fold over the buffer's lines -/

/-- The fold from a line number on, on a nonempty list of lines: the first line's step, then the rest. -/
theorem fold_cons (room : Room) (p : PState) (n : Nat) (l : List UInt8) (ls : List (List UInt8)) :
    (if n = 0 then streamM room p (l :: ls) else linesM room p (l :: ls)) =
      (match (match lineRecord l with
          | some r => applyLineMF2 room p r n
          | none => .error .exhausted) with
        | .ok p' => linesM room p' ls
        | .error e => .error e) := by
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, streamM_cons, headStep]
  · simp only [hn, ↓reduceIte, linesM_cons, lineStep]
    cases lineRecord l with
    | none => rfl
    | some r => dsimp only; rw [applyLineM_succ room p r hn]

/-- **THE LINK.** On a buffer that fits a machine word, the stream loop with con-leche's line specification as
its reader, from any position inside the buffer (or at its end), is the fold over the lines of the bytes from
there: `streamM` at line number `0`, `linesM` at any other. -/
theorem loopM_rdSpec (room : Room) {b : ByteArray} (hb : b.size < USize.size) :
    ∀ (i : USize) (p : PState) (n : Nat), i.toNat ≤ b.size →
      loopMF2 rdSpec room p b i n =
        (if n = 0 then streamM room p (splitLines (b.data.toList.drop i.toNat))
          else linesM room p (splitLines (b.data.toList.drop i.toNat))) := by
  suffices H : ∀ k (i : USize) (p : PState) (n : Nat), b.size - i.toNat = k → i.toNat ≤ b.size →
      loopMF2 rdSpec room p b i n =
        (if n = 0 then streamM room p (splitLines (b.data.toList.drop i.toNat))
          else linesM room p (splitLines (b.data.toList.drop i.toNat))) from
    fun i p n hi => H _ i p n rfl hi
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i p n hk hi
  have hbu := usize_toNat_eq hb
  have hT := tailAt_eq hb i
  rw [loopMF2]
  by_cases hlt : i < b.usize
  · rw [dite_eq_left hlt]
    have hlt' : i.toNat < b.size := by
      have := USize.lt_iff_toNat_lt.mp hlt; rwa [hbu] at this
    have hTne : b.data.toList.drop i.toNat ≠ [] := by
      simp only [ne_eq, List.drop_eq_nil_iff, Array.length_toList]
      show ¬ b.size ≤ i.toNat
      omega
    have hlr : lineRest b i = (b.data.toList.drop i.toNat).takeWhile (· != 10) := by
      unfold lineRest; rw [hT]
    rw [splitLines_eq hTne, fold_cons]
    simp only [rdSpec, hlr]
    cases hr : lineRecord ((b.data.toList.drop i.toNat).takeWhile (· != 10)) with
    | none => rfl
    | some r =>
      simp only [Option.map_some]
      cases ha : applyLineMF2 room p r n with
      | error e => rfl
      | ok p' =>
        simp only
        have hsplit := (List.takeWhile_append_dropWhile (p := (· != (10 : UInt8)))
          (l := b.data.toList.drop i.toNat))
        have hlenT : (b.data.toList.drop i.toNat).length = b.size - i.toNat := by simp
        cases hd : (b.data.toList.drop i.toNat).dropWhile (· != 10) with
        | nil =>
          rw [hd, List.append_nil] at hsplit
          have hj : nextLine b i = 0 := by
            rw [nextLine_eq, hlr, hT, hsplit]
            simp
          simp only [hj, linesM_nil]
          rfl
        | cons c R =>
          rw [hd] at hsplit
          obtain ⟨L, hL⟩ : ∃ L, L = (b.data.toList.drop i.toNat).takeWhile (· != 10) := ⟨_, rfl⟩
          rw [← hL] at hsplit hlr
          have hlen : L.length + 1 + R.length = b.size - i.toNat := by
            rw [← hlenT, ← hsplit]; simp; omega
          have hjN : i.toNat + L.length + 1 < USize.size := by omega
          have hj : nextLine b i = (i.toNat + L.length + 1).toUSize := by
            rw [nextLine_eq, hlr, hT]
            have : L.length < (b.data.toList.drop i.toNat).length := by
              rw [← hsplit]; simp
            simp only [this, ↓reduceIte]
          have hjv : ((i.toNat + L.length + 1).toUSize).toNat = i.toNat + L.length + 1 := by
            simp only [Nat.toUSize_eq]
            exact USize.toNat_ofNat_of_lt' hjN
          have hj0 : (((i.toNat + L.length + 1).toUSize) == 0) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro h0
            have := congrArg USize.toNat h0
            rw [hjv] at this
            simp at this
          have hij : i < (i.toNat + L.length + 1).toUSize := by
            rw [USize.lt_iff_toNat_lt, hjv]; omega
          simp only [hj, hj0, Bool.false_eq_true, ↓reduceIte, dite_eq_left hij]
          have hdrop : b.data.toList.drop ((i.toNat + L.length + 1).toUSize).toNat = R := by
            rw [hjv, show i.toNat + L.length + 1 = i.toNat + (L.length + 1) by omega, ← List.drop_drop,
              ← hsplit]
            simp
          rw [ih (b.size - ((i.toNat + L.length + 1).toUSize).toNat) (by rw [hjv]; omega) _ p' (n + 1) rfl
            (by rw [hjv]; omega), hdrop]
          simp
  · rw [dite_eq_right hlt]
    have hge : b.size ≤ i.toNat := by
      have := mt USize.lt_iff_toNat_lt.mpr hlt; rw [hbu] at this; omega
    have : b.data.toList.drop i.toNat = [] := by
      simp only [List.drop_eq_nil_iff, Array.length_toList]; exact hge
    rw [this, splitLines_nil]
    by_cases hn : n = 0 <;> simp [hn]

/-- **THE LINK, from the buffer's start.** -/
theorem loopM_rdSpec_zero (room : Room) (p : PState) {b : ByteArray} (h : b.size < USize.size) :
    loopMF2 rdSpec room p b 0 0 = streamM room p (splitLines b.data.toList) := by
  rw [loopM_rdSpec room h 0 p 0 (by simp)]
  simp

end ConLecheX86.F2.Prove.F1.Lines
