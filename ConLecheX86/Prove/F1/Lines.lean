import ConLecheX86.M5.Parse
import ConLeche.Verify.Scan.Proof.Line

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.Prove.F1.Lines

/-! ## Definitions -/

def lineStep (room : Room) (p : PState) (l : List UInt8) : Except Exit PState :=
  match lineRecord l with
  | some r => applyLineM room p r 1
  | none => .error .exhausted

/-- The stream's first line (the header). -/
def headStep (room : Room) (p : PState) (l : List UInt8) : Except Exit PState :=
  match lineRecord l with
  | some r => applyLineM room p r 0
  | none => .error .exhausted

/-- Lines that are not the stream's first, in order. -/
def linesM (room : Room) : PState → List (List UInt8) → Except Exit PState
  | p, [] => .ok p
  | p, l :: ls => match lineStep room p l with
    | .ok p' => linesM room p' ls
    | .error e => .error e

/-- A whole stream's lines: the header first. -/
def streamM (room : Room) (p : PState) : List (List UInt8) → Except Exit PState
  | [] => .ok p
  | l :: ls => match headStep room p l with
    | .ok p' => linesM room p' ls
    | .error e => .error e

/-- The specification's line reader. -/
def rdSpec : LineReader := fun b i => (lineRecord (lineRest b i)).map (·, nextLine b i)

/-- con-leche's split of one chunk into lines: each line is the bytes up to its LF (LF dropped); bytes after
the last LF, if any, are one more line; the empty list has no line. Structural: a LF starts a new line after
an empty one; any other byte is put in front of the first line of the rest (or is a line of its own at the
end). `splitLines_eq` is the reading by `takeWhile` / `dropWhile`. -/
def splitLines : List UInt8 → List (List UInt8)
  | [] => []
  | c :: cs =>
    if c = 10 then [] :: splitLines cs
    else match splitLines cs with
      | [] => [[c]]
      | l :: ls => (c :: l) :: ls

/-- The bytes of lines, each followed by its LF. -/
def enc (ls : List (List UInt8)) : List UInt8 := ls.flatMap (· ++ [10])

/-! ## The reader -/

/-- **The specification's reader is sound.** -/
theorem rdSpec_sound : ReaderSound rdSpec := by
  intro b i r j h
  simp only [rdSpec, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r', hr, rfl, rfl⟩ := h
  exact ⟨hr, rfl⟩

/-! ## One line, the folds -/

/-- Every line number but `0` is read the same way. -/
theorem applyLineM_succ (room : Room) (p : PState) (r : LineRec) {n : Nat} (hn : n ≠ 0) :
    applyLineM room p r n = applyLineM room p r 1 := by
  have h1 : (n == 0) = false := by simpa using hn
  unfold applyLineM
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

@[simp] theorem splitLines_nil : splitLines [] = [] := rfl

theorem splitLines_lf (cs : List UInt8) : splitLines (10 :: cs) = [] :: splitLines cs := by
  simp [splitLines]

theorem splitLines_cons_ne {c : UInt8} (hc : c ≠ 10) (cs : List UInt8) :
    splitLines (c :: cs) = (match splitLines cs with
      | [] => [[c]]
      | l :: ls => (c :: l) :: ls) := by
  simp [splitLines, hc]

theorem splitLines_ne_nil {x : List UInt8} (h : x ≠ []) : splitLines x ≠ [] := by
  cases x with
  | nil => exact absurd rfl h
  | cons c cs =>
    by_cases hc : c = 10
    · subst hc; rw [splitLines_lf]; simp
    · rw [splitLines_cons_ne hc]
      cases splitLines cs <;> simp

theorem splitLines_cons_of_ne_nil {x : List UInt8} (h : x ≠ []) : ∃ l ls, splitLines x = l :: ls := by
  have hn := splitLines_ne_nil h
  revert hn
  cases splitLines x with
  | nil => intro hn; exact absurd rfl hn
  | cons l ls => intro _; exact ⟨l, ls, rfl⟩

@[simp] theorem enc_nil : enc [] = [] := rfl

@[simp] theorem enc_cons (l : List UInt8) (ls : List (List UInt8)) : enc (l :: ls) = l ++ 10 :: enc ls := by
  simp [enc]

theorem enc_append (ls₁ ls₂ : List (List UInt8)) : enc (ls₁ ++ ls₂) = enc ls₁ ++ enc ls₂ := by
  simp [enc]

/-- **No line holds a LF.** -/
theorem splitLines_noLF {x : List UInt8} : ∀ l ∈ splitLines x, (10 : UInt8) ∉ l := by
  induction x with
  | nil => simp
  | cons c cs ih =>
    by_cases hc : c = 10
    · subst hc
      rw [splitLines_lf]
      intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp
      · exact ih l hl
    · rw [splitLines_cons_ne hc]
      revert ih
      cases splitLines cs with
      | nil =>
        intro _ l hl
        simp only [List.mem_singleton] at hl
        subst hl
        simp only [List.mem_singleton]
        exact fun h => hc h.symm
      | cons l₀ ls =>
        intro ih l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp only [List.mem_cons, not_or]
          exact ⟨fun h => hc h.symm, ih l₀ (by simp)⟩
        · exact ih l (by simp [hl])

/-- A line without LF, followed by a LF, is the first line. -/
theorem splitLines_line_lf {l : List UInt8} (hl : (10 : UInt8) ∉ l) (r : List UInt8) :
    splitLines (l ++ 10 :: r) = l :: splitLines r := by
  induction l with
  | nil => exact splitLines_lf r
  | cons c l ih =>
    have hc : c ≠ 10 := fun h => hl (by simp [h])
    have hl' : (10 : UInt8) ∉ l := fun h => hl (by simp [h])
    rw [List.cons_append, splitLines_cons_ne hc, ih hl']

/-- A nonempty list without LF is one line. -/
theorem splitLines_noLF_self {x : List UInt8} (hx : x ≠ []) (h : (10 : UInt8) ∉ x) : splitLines x = [x] := by
  induction x with
  | nil => exact absurd rfl hx
  | cons c cs ih =>
    have hc : c ≠ 10 := fun e => h (by simp [e])
    have hcs : (10 : UInt8) ∉ cs := fun e => h (by simp [e])
    rw [splitLines_cons_ne hc]
    by_cases hn : cs = []
    · subst hn; rfl
    · rw [ih hn hcs]

/-- `splitLines` read by `takeWhile` / `dropWhile`: the first line is the bytes up to the first LF, the rest are
the lines after it. -/
theorem splitLines_eq {x : List UInt8} (hx : x ≠ []) :
    splitLines x = x.takeWhile (· != 10) ::
      (match x.dropWhile (· != 10) with
        | [] => []
        | _ :: r => splitLines r) := by
  have hsplit := (List.takeWhile_append_dropWhile (p := (· != (10 : UInt8))) (l := x))
  have hnot : (10 : UInt8) ∉ x.takeWhile (· != 10) := by
    intro h
    have := List.all_eq_true.mp (List.all_takeWhile (p := (· != (10 : UInt8))) (l := x)) 10 h
    simp at this
  cases hd : x.dropWhile (· != 10) with
  | nil =>
    rw [hd, List.append_nil] at hsplit
    have hnotx : (10 : UInt8) ∉ x := fun h => hnot (by rw [hsplit]; exact h)
    rw [splitLines_noLF_self hx hnotx, hsplit]
  | cons c r =>
    have hc : c = 10 := by
      have := List.head_dropWhile_not (p := (· != (10 : UInt8))) (l := x) (by rw [hd]; simp)
      simp only [hd, List.head_cons, bne_eq_false_iff_eq] at this
      exact this
    subst hc
    rw [hd] at hsplit
    conv => lhs; rw [← hsplit]
    exact splitLines_line_lf hnot r

/-- **Bytes that are empty or end with a LF are the encoding of their lines.** -/
theorem enc_splitLines_lf {x : List UInt8} (h : x = [] ∨ x.getLast? = some 10) : enc (splitLines x) = x := by
  induction x with
  | nil => rfl
  | cons c cs ih =>
    have h' : cs = [] ∨ cs.getLast? = some 10 := by
      rcases h with h | h
      · cases h
      · by_cases hn : cs = []
        · exact Or.inl hn
        · right
          rw [List.getLast?_cons] at h
          cases hcs : cs.getLast? with
          | none => simp at hcs; exact absurd hcs hn
          | some v => rw [hcs] at h; simpa using h
    by_cases hc : c = 10
    · subst hc
      rw [splitLines_lf, enc_cons, ih h']
      rfl
    · have hcs : cs ≠ [] := by
        rintro rfl
        rcases h with h | h
        · cases h
        · simp at h; exact hc h
      obtain ⟨l, ls, hls⟩ := splitLines_cons_of_ne_nil hcs
      have ih' := ih h'
      rw [splitLines_cons_ne hc, hls]
      rw [hls] at ih'
      simp only [enc_cons, List.cons_append] at ih' ⊢
      rw [ih']

/-- **Bytes that do not end with a LF are the encoding of their lines without the last LF.** -/
theorem enc_splitLines_nlf {x : List UInt8} (h1 : x ≠ []) (h2 : x.getLast? ≠ some 10) :
    enc (splitLines x) = x ++ [10] := by
  induction x with
  | nil => exact absurd rfl h1
  | cons c cs ih =>
    by_cases hn : cs = []
    · subst hn
      have hc : c ≠ 10 := by intro e; apply h2; simp [e]
      rw [splitLines_cons_ne hc]
      rfl
    · have h2' : cs.getLast? ≠ some 10 := by
        rw [List.getLast?_cons] at h2
        cases hcs : cs.getLast? with
        | none => simp
        | some v => rw [hcs] at h2; simpa using h2
      have ih' := ih hn h2'
      by_cases hc : c = 10
      · subst hc
        rw [splitLines_lf, enc_cons, ih']
        rfl
      · obtain ⟨l, ls, hls⟩ := splitLines_cons_of_ne_nil hn
        rw [splitLines_cons_ne hc, hls]
        rw [hls] at ih'
        simp only [enc_cons, List.cons_append] at ih' ⊢
        rw [ih']

/-- **The lines of bytes that end with a LF, followed by more bytes.** -/
theorem splitLines_append {a : List UInt8} (b : List UInt8) (h : a.getLast? = some 10) :
    splitLines (a ++ b) = splitLines a ++ splitLines b := by
  induction a with
  | nil => simp at h
  | cons c a ih =>
    by_cases hn : a = []
    · subst hn
      have hc : c = 10 := by simpa using h
      subst hc
      rw [List.singleton_append, splitLines_lf, splitLines_lf]
      rfl
    · have h' : a.getLast? = some 10 := by
        rw [List.getLast?_cons] at h
        cases hcs : a.getLast? with
        | none => simp at hcs; exact absurd hcs hn
        | some v => rw [hcs] at h; simpa using h
      have ih' := ih h'
      rw [List.cons_append]
      by_cases hc : c = 10
      · subst hc
        rw [splitLines_lf, splitLines_lf, ih']
        rfl
      · obtain ⟨l, ls, hls⟩ := splitLines_cons_of_ne_nil hn
        rw [splitLines_cons_ne hc, splitLines_cons_ne hc, ih', hls]
        rfl

/-! ## The link: `loopM` with the specification's reader is the fold over the buffer's lines -/

theorem usize_toNat_eq {b : ByteArray} (h : b.size < USize.size) : b.usize.toNat = b.size := by
  rw [toNat_usize, Nat.mod_eq_of_lt h]

theorem tailAt_eq {b : ByteArray} (h : b.size < USize.size) (i : USize) :
    tailAt b i = b.data.toList.drop i.toNat := by
  unfold tailAt; rw [bytes_eq_of_size_lt h]

/-- The fold from a line number on, on a nonempty list of lines: the first line's step, then the rest. -/
theorem fold_cons (room : Room) (p : PState) (n : Nat) (l : List UInt8) (ls : List (List UInt8)) :
    (if n = 0 then streamM room p (l :: ls) else linesM room p (l :: ls)) =
      (match (match lineRecord l with
          | some r => applyLineM room p r n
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
      loopM rdSpec room p b i n =
        (if n = 0 then streamM room p (splitLines (b.data.toList.drop i.toNat))
          else linesM room p (splitLines (b.data.toList.drop i.toNat))) := by
  suffices H : ∀ k (i : USize) (p : PState) (n : Nat), b.size - i.toNat = k → i.toNat ≤ b.size →
      loopM rdSpec room p b i n =
        (if n = 0 then streamM room p (splitLines (b.data.toList.drop i.toNat))
          else linesM room p (splitLines (b.data.toList.drop i.toNat))) from
    fun i p n hi => H _ i p n rfl hi
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i p n hk hi
  have hbu := usize_toNat_eq hb
  have hT := tailAt_eq hb i
  rw [loopM]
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
      cases ha : applyLineM room p r n with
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
    loopM rdSpec room p b 0 0 = streamM room p (splitLines b.data.toList) := by
  rw [loopM_rdSpec room h 0 p 0 (by simp)]
  simp

end ConLecheX86.Prove.F1.Lines
