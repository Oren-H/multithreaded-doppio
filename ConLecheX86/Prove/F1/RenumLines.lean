import ConLecheX86.M5.RenumDense
import ConLecheX86.Prove.F1.Lines

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Renum ConLecheX86.Prove.F1.Lines

namespace ConLecheX86.Prove.F1.RenumLines

/-! ## The folds -/

/-- One line that is not the stream's first: its record renumbered and applied. -/
def lineStepR (app : Applier) (x : PState × RenMap) (l : List UInt8) : Except Exit (PState × RenMap) :=
  match lineRecord l with
  | some r => stepR app x r 1
  | none => .error .exhausted

/-- The stream's first line. -/
def headStepR (app : Applier) (x : PState × RenMap) (l : List UInt8) : Except Exit (PState × RenMap) :=
  match lineRecord l with
  | some r => stepR app x r 0
  | none => .error .exhausted

/-- Lines that are not the stream's first, in order. -/
def linesR (app : Applier) : PState × RenMap → List (List UInt8) → Except Exit (PState × RenMap)
  | x, [] => .ok x
  | x, l :: ls => match lineStepR app x l with
    | .ok x' => linesR app x' ls
    | .error e => .error e

/-- A whole stream's lines. -/
def streamR (app : Applier) (x : PState × RenMap) : List (List UInt8) → Except Exit (PState × RenMap)
  | [] => .ok x
  | l :: ls => match headStepR app x l with
    | .ok x' => linesR app x' ls
    | .error e => .error e

theorem linesR_cons (app : Applier) (x : PState × RenMap) (l : List UInt8) (ls : List (List UInt8)) :
    linesR app x (l :: ls) =
      (match lineStepR app x l with
        | .ok x' => linesR app x' ls
        | .error e => .error e) := rfl

theorem streamR_cons (app : Applier) (x : PState × RenMap) (l : List UInt8) (ls : List (List UInt8)) :
    streamR app x (l :: ls) =
      (match headStepR app x l with
        | .ok x' => linesR app x' ls
        | .error e => .error e) := rfl

theorem linesR_append (app : Applier) (x : PState × RenMap) (ls₁ ls₂ : List (List UInt8)) :
    linesR app x (ls₁ ++ ls₂) =
      (match linesR app x ls₁ with
        | .ok x' => linesR app x' ls₂
        | .error e => .error e) := by
  induction ls₁ generalizing x with
  | nil => rfl
  | cons l ls ih =>
    rw [List.cons_append, linesR_cons, linesR_cons]
    cases lineStepR app x l with
    | ok x' => exact ih x'
    | error e => rfl

/-! ## A stream without gaps -/

/-! ## The folds are the reader's parse -/

/-- An applier reads every line number but `0` in the same way. -/
def AppSucc (app : Applier) : Prop := ∀ (p : PState) (r : LineRec) (n : Nat), n ≠ 0 → app p r n = app p r 1

theorem stepR_succ {app : Applier} (hA : AppSucc app) (x : PState × RenMap) (r : LineRec) {n : Nat} (hn : n ≠ 0) :
    stepR app x r n = stepR app x r 1 := by
  unfold stepR
  cases renLine x.2 r with
  | none => rfl
  | some y => dsimp only; rw [hA x.1 y.1 n hn]

/-- A successful fold over lines reads every line's record. -/
theorem linesR_records {app : Applier} (hA : AppSucc app) : ∀ {ls : List (List UInt8)} {x x' : PState × RenMap} {n : Nat}, n ≠ 0 →
    linesR app x ls = .ok x' → ∃ rs, ls.mapM lineRecord = some rs ∧ foldR app x rs n = .ok x'
  | [], x, x', n, _, h => ⟨[], rfl, h⟩
  | l :: ls, x, x', n, hn, h => by
    rw [linesR_cons] at h
    unfold lineStepR at h
    cases hr : lineRecord l with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      dsimp only at h
      cases h1 : stepR app x r 1 with
      | error e => rw [h1] at h; cases h
      | ok x1 =>
        rw [h1] at h
        obtain ⟨rs, h2, h3⟩ := linesR_records hA (Nat.succ_ne_zero n) h
        refine ⟨r :: rs, ?_, ?_⟩
        · rw [List.mapM_cons, hr, h2]; rfl
        · unfold foldR; rw [stepR_succ hA x r hn, h1]; exact h3

theorem streamR_records {app : Applier} (hA : AppSucc app) {ls : List (List UInt8)} {x x' : PState × RenMap}
    (h : streamR app x ls = .ok x') :
    ∃ rs, ls.mapM lineRecord = some rs ∧ foldR app x rs 0 = .ok x' := by
  cases ls with
  | nil => exact ⟨[], rfl, h⟩
  | cons l ls =>
    rw [streamR_cons] at h
    unfold headStepR at h
    cases hr : lineRecord l with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      dsimp only at h
      cases h1 : stepR app x r 0 with
      | error e => rw [h1] at h; cases h
      | ok x1 =>
        rw [h1] at h
        obtain ⟨rs, h2, h3⟩ := linesR_records hA Nat.one_ne_zero h
        refine ⟨r :: rs, ?_, ?_⟩
        · rw [List.mapM_cons, hr, h2]; rfl
        · unfold foldR; rw [h1]; exact h3

/-- **The records of the buffer's lines are what the line reader reads**, from any position inside the buffer. -/
theorem reads_of_lines {b : ByteArray} (hb : b.size < USize.size) :
    ∀ (i : USize) (rs : List LineRec), i.toNat ≤ b.size →
      (splitLines (b.data.toList.drop i.toNat)).mapM lineRecord = some rs → Reads rdLine b i rs := by
  suffices H : ∀ k (i : USize) (rs : List LineRec), b.size - i.toNat = k → i.toNat ≤ b.size →
      (splitLines (b.data.toList.drop i.toNat)).mapM lineRecord = some rs → Reads rdLine b i rs from
    fun i rs hi h => H _ i rs rfl hi h
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i rs hk hi h
  have hbu := usize_toNat_eq hb
  have hT := tailAt_eq hb i
  have hlenT : (b.data.toList.drop i.toNat).length = b.size - i.toNat := by simp
  by_cases hlt : i < b.usize
  · have hlt' : i.toNat < b.size := by
      have := USize.lt_iff_toNat_lt.mp hlt; rwa [hbu] at this
    have hTne : b.data.toList.drop i.toNat ≠ [] := by
      intro e; rw [e] at hlenT; rw [List.length_nil] at hlenT; omega
    have hlr : lineRest b i = (b.data.toList.drop i.toNat).takeWhile (· != 10) := by
      unfold lineRest; rw [hT]
    rw [splitLines_eq hTne, List.mapM_cons, ← hlr] at h
    cases hr : lineRecord (lineRest b i) with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      have hrd : rdLine b i = some (r, nextLine b i) := by unfold rdLine; rw [hr]; rfl
      cases hd : (b.data.toList.drop i.toNat).dropWhile (· != 10) with
      | nil =>
        rw [hd] at h
        cases h
        refine .last hlt hrd ?_
        have h0 : nextLine b i = 0 := by
          by_cases hnz : nextLine b i = 0
          · exact hnz
          · have h1 := dropWhile_nextLine hnz
            rw [hT, hd] at h1
            cases h1
        rw [h0]
        rfl
      | cons c R =>
        rw [hd] at h
        dsimp only at h
        have hnz : nextLine b i ≠ 0 := by
          intro h0
          have h1 := dropWhile_nextLine_zero h0
          rw [hT, hd] at h1
          cases h1
        have h1 := dropWhile_nextLine hnz
        rw [hT, hd] at h1
        have hR : R = tailAt b (nextLine b i) := (List.cons.inj h1).2
        have hij := lt_nextLine hnz
        have hijN := USize.lt_iff_toNat_lt.mp hij
        have hjN := toNat_nextLine (nextLine_ne_zero_iff.mp hnz)
        have hlt2 := nextLine_ne_zero_iff.mp hnz
        rw [hT, hlenT] at hlt2
        have hjle : (nextLine b i).toNat ≤ b.size := by omega
        rw [hR, tailAt_eq hb] at h
        cases h2 : (splitLines (b.data.toList.drop (nextLine b i).toNat)).mapM lineRecord with
        | none => rw [h2] at h; cases h
        | some rs1 =>
          rw [h2] at h
          cases h
          exact .line hlt hrd (beq_eq_false_iff_ne.mpr hnz) hij (ih _ (by omega) _ rs1 rfl hjle h2)
  · have hge : b.size ≤ i.toNat := by
      have := mt USize.lt_iff_toNat_lt.mpr hlt; rw [hbu] at this; omega
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact hge)] at h
    cases h
    exact .done hlt

end ConLecheX86.Prove.F1.RenumLines
