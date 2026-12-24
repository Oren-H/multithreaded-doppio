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

/-! ## One line, the folds -/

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

end ConLecheX86.Prove.F1.Lines
