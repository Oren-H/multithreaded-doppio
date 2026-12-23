import ConLecheX86.Prove.Pins.View

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Link

namespace ConLecheX86.Prove.Pins

/-! ## The literals the lemmas test against -/

theorem lit_lbrack : lit "[" = [91] := by decide +kernel

theorem lit_close : lit "]}" = [93, 125] := by decide +kernel

/-! ## 1. Lines from bytes -/

theorem flat_nil : Flat [] = [] := rfl

theorem flat_cons (l : List UInt8) (ls : Lines) : Flat (l :: ls) = l ++ 10 :: Flat ls := by
  simp [Flat]

theorem flat_append (ls0 ls1 : Lines) : Flat (ls0 ++ ls1) = Flat ls0 ++ Flat ls1 := by
  simp [Flat]

theorem noLF_nil : NoLF [] := by simp [NoLF]

theorem noLF_cons {l : List UInt8} {ls : Lines} : NoLF (l :: ls) ↔ (10 : UInt8) ∉ l ∧ NoLF ls := by
  simp [NoLF]

theorem noLF_append {ls0 ls1 : Lines} : NoLF (ls0 ++ ls1) ↔ NoLF ls0 ∧ NoLF ls1 := by
  simp only [NoLF, List.mem_append]
  constructor
  · intro h; exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h0, h1⟩ l (hl | hl)
    · exact h0 l hl
    · exact h1 l hl

/-- The machine's byte LF is the grammar's byte 10. -/
theorem ofBitVec_eq_ten {a : BitVec 8} : UInt8.ofBitVec a = 10 ↔ a = 0x0A#8 := by
  constructor
  · intro h
    have := congrArg UInt8.toBitVec h
    simpa using this
  · rintro rfl; rfl

theorem ten_not_mem_bytesU {L : List (BitVec 8)} (h : 0x0A#8 ∉ L) : (10 : UInt8) ∉ F1.bytesU L := by
  simp only [F1.bytesU, List.mem_map, not_exists, not_and]
  intro a ha he
  exact h (ofBitVec_eq_ten.1 he ▸ ha)

theorem bytesU_append (L L' : List (BitVec 8)) : F1.bytesU (L ++ L') = F1.bytesU L ++ F1.bytesU L' := by
  simp [F1.bytesU]

/-- No whole line in the first 0 bytes. -/
theorem linesAt_nil (L : List (BitVec 8)) : LinesAt L 0 [] :=
  ⟨Nat.zero_le _, by simp [F1.bytesU, Flat], noLF_nil⟩

/-- **One line**: the bytes up to the first LF at `k` are the line `F1.line L`, read in `k + 1` bytes. -/
theorem linesAt_one {L : List (BitVec 8)} {k : Nat} (hk : k < L.length) (hlf : L[k] = 0x0A#8)
    (hno : 0x0A#8 ∉ L.take k) :
    LinesAt L (k + 1) [F1.line L] ∧ F1.line L = F1.bytesU (L.take k) := by
  have hne : ∀ j (hj : j < k), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    apply hno
    have hm : (L.take k)[j]'(by simp; omega) ∈ L.take k := List.getElem_mem _
    rw [List.getElem_take] at hm
    rw [he] at hm
    exact hm
  have hline : F1.line L = F1.bytesU (L.take k) := by
    rw [F1.line_drop (Nat.le_of_lt hk) hne, F1.line_of_lf hk hlf, List.append_nil]
  refine ⟨⟨hk, ?_, ?_⟩, hline⟩
  · rw [List.take_add_one, List.getElem?_eq_getElem hk, hlf, bytesU_append, hline]
    simp [Flat, F1.bytesU]
  · rw [noLF_cons, hline]
    exact ⟨ten_not_mem_bytesU hno, noLF_nil⟩

/-- **Lines after lines**. -/
theorem linesAt_append {L : List (BitVec 8)} {n n' : Nat} {ls0 ls1 : Lines} (h0 : LinesAt L n ls0)
    (h1 : LinesAt (L.drop n) n' ls1) : LinesAt L (n + n') (ls0 ++ ls1) := by
  obtain ⟨hn, hb0, hl0⟩ := h0
  obtain ⟨hn', hb1, hl1⟩ := h1
  rw [List.length_drop] at hn'
  refine ⟨by omega, ?_, noLF_append.2 ⟨hl0, hl1⟩⟩
  rw [List.take_add, bytesU_append, hb0, hb1, flat_append]

/-- The bytes of the lines a reader read are the front of `L`. -/
theorem linesAt_take {L : List (BitVec 8)} {n : Nat} {ls : Lines} (h : LinesAt L n ls) :
    F1.bytesU (L.take n) = Flat ls := h.2.1

/-! ## 2. M6's line splitter on whole lines -/

/-- The accumulator of finished lines only goes in front. -/
theorem splitLines_go_acc :
    ∀ (bs : List UInt8) (acc : Lines) (cur : List UInt8),
      splitLines.go acc cur bs = (splitLines.go [] cur bs).map (acc.reverse ++ ·)
  | [], acc, cur => by
    simp only [splitLines.go]
    cases cur.isEmpty <;> simp
  | x :: xs, acc, cur => by
    simp only [splitLines.go]
    split
    · rw [splitLines_go_acc xs (cur.reverse :: acc), splitLines_go_acc xs [cur.reverse], Option.map_map]
      congr 1
      funext ys
      simp
    · rw [splitLines_go_acc xs acc (x :: cur)]

/-- One line, then its LF. -/
theorem splitLines_go_line {acc : Lines} :
    ∀ {cur l : List UInt8} {rest : List UInt8}, (10 : UInt8) ∉ l →
      splitLines.go acc cur (l ++ 10 :: rest) = splitLines.go ((cur.reverse ++ l) :: acc) [] rest
  | cur, [], rest, _ => by simp [splitLines.go]
  | cur, x :: l, rest, h => by
    have hx : x ≠ 10 := fun he => h (he ▸ List.mem_cons_self)
    have hl : (10 : UInt8) ∉ l := fun hm => h (List.mem_cons_of_mem _ hm)
    have hb : (x == 10) = false := by simpa using hx
    simp only [List.cons_append, splitLines.go, hb, Bool.false_eq_true, ite_false]
    rw [splitLines_go_line hl]
    simp

/-- Whole lines. -/
theorem splitLines_go_flat :
    ∀ {ls : Lines} {acc : Lines} {rest : List UInt8}, NoLF ls →
      splitLines.go acc [] (Flat ls ++ rest) = splitLines.go (ls.reverse ++ acc) [] rest
  | [], acc, rest, _ => by simp [Flat]
  | l :: ls, acc, rest, h => by
    obtain ⟨hl, hls⟩ := noLF_cons.1 h
    rw [flat_cons, List.append_assoc, List.cons_append, splitLines_go_line hl, splitLines_go_flat hls]
    simp

/-- **Whole lines, then any bytes**. -/
theorem splitLines_flat_append {ls : Lines} (h : NoLF ls) (bs : List UInt8) :
    splitLines (Flat ls ++ bs) = (splitLines bs).map (ls ++ ·) := by
  unfold splitLines
  rw [splitLines_go_flat h, List.append_nil, splitLines_go_acc, List.reverse_reverse]

/-- **Whole lines**. -/
theorem splitLines_flat {ls : Lines} (h : NoLF ls) : splitLines (Flat ls) = some ls := by
  have := splitLines_flat_append h []
  rw [List.append_nil] at this
  rw [this]
  simp [splitLines, splitLines.go]

/-- The dump reader after the splitter (`scanDumpL` on its lines). -/
def dumpOfLines (ls : Lines) : Option PDump := do
  match ls with
  | l0 :: l1 :: ls =>
    if l0 != lit "\x7b" then none
    if l1 != lit "\"format\":\"con-leche-natop-pins/4\"," then none
    let (tc, ls) ← rdHeader none ls
    let tc ← tc
    let ops ← rdOps (ls.length + 1) ls
    pure ⟨tc, ops⟩
  | _ => none

theorem scanDumpL_eq (bs : List UInt8) : scanDumpL bs = (splitLines bs).bind dumpOfLines := rfl

/-- **The dump on whole lines**. -/
theorem scanDumpL_flat {ls : Lines} (h : NoLF ls) : scanDumpL (Flat ls) = dumpOfLines ls := by
  rw [scanDumpL_eq, splitLines_flat h]; rfl

/-- **The dump on the bytes the machine read**: the slice's bytes `D` are the whole lines `ls` the reader
stepped over (to the slice's end). -/
theorem scanDumpL_linesAt {D T : List (BitVec 8)} {ls : Lines} (h : LinesAt (D ++ T) D.length ls) :
    scanDumpL (F1.bytesU D) = dumpOfLines ls := by
  have := linesAt_take h
  rw [List.take_left] at this
  rw [this, scanDumpL_flat h.2.2]

/-! ## 3. An entry line: the entry at its front, then the end test -/

/-- **`rdEntryLine` is `rdEntry` and the end test** (the line ends after the entry, or after one comma). -/
theorem rdEntryLine_eq (l : List UInt8) :
    rdEntryLine l = (rdEntry l).bind fun (e, r) =>
      if r = [] then some (e, false) else if r = [44] then some (e, true) else none := by
  unfold rdEntryLine rdEntry
  cases strip (lit "[") l with
  | none => rfl
  | some xs =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases rdStr xs with
    | none => rfl
    | some p =>
      obtain ⟨tag, ys⟩ := p
      simp only [Option.bind_some]
      cases rdArgs tag ys with
      | none => rfl
      | some q =>
        obtain ⟨e, r⟩ := q
        simp only [Option.bind_some]
        match r with
        | [] => rfl
        | [a] =>
          by_cases ha : a = 44
          · subst ha; rfl
          · simp only [List.cons.injEq, ha, and_true, ite_false, List.cons_ne_nil]
            split <;> simp_all
        | _ :: _ :: _ => simp

/-! ## 4. The one-pass readers do not look past what they read -/

/-- A step of the build monad whose first part succeeds. -/
theorem sb_bind_of {α β : Type} {x : SB α} {f : α → SB β} {st st1 : Store} {a : α}
    (h : x st = some (a, st1)) : (x >>= f) st = f a st1 := by
  change StateT.bind x f st = _
  unfold StateT.bind
  rw [h]; rfl

theorem strip_some_cons {p : UInt8} {ps xs ys : List UInt8} (h : strip (p :: ps) xs = some ys) :
    ∃ xs', xs = p :: xs' := by
  cases xs with
  | nil => simp [strip] at h
  | cons x xs =>
    simp only [strip] at h
    split at h
    · next hx =>
      have : p = x := by simpa using hx
      exact ⟨xs, by rw [this]⟩
    · simp at h

/-- An entry line starts with `[`, so it is not the closing line `]}`. -/
theorem rdEntryLine_close {l : List UInt8} {p : PEnt × Bool} (h : rdEntryLine l = some p) :
    (l == lit "]}") = false := by
  unfold rdEntryLine at h
  cases hs : strip (lit "[") l with
  | none => simp [hs] at h
  | some xs =>
    rw [lit_lbrack] at hs
    obtain ⟨l', rfl⟩ := strip_some_cons hs
    rw [lit_close]
    simp

/-! ### The general form: what follows the lines read is handed on -/

/-- **`entriesF` does not look past the lines it reads**: on success with the lines `rest` left, the same lines
followed by `ls'` read the same way and leave `rest ++ ls'`. -/
theorem entriesF_append {anonH lzH : Handle} (ls' : Lines) :
    ∀ {ls : Lines} {tab tab' : Array HVal} {rest : Lines} {st st' : Store},
      entriesF anonH lzH ls tab st = some ((tab', rest), st') →
      entriesF anonH lzH (ls ++ ls') tab st = some ((tab', rest ++ ls'), st')
  | [], tab, tab', rest, st, st', h => by
    simp [entriesF, need] at h
  | l :: ls, tab, tab', rest, st, st', h => by
    rw [List.cons_append]
    simp only [entriesF] at h ⊢
    by_cases hl : (l == lit "]}") = true
    · simp only [hl, ite_true, sb_pure_eq_some, Prod.mk.injEq] at h ⊢
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨⟨rfl, rfl⟩, rfl⟩
    · simp only [hl, Bool.false_eq_true, ite_false] at h ⊢
      cases he : rdEntryLine l with
      | none => simp [he, need] at h
      | some p =>
        obtain ⟨e, more⟩ := p
        cases more with
        | true =>
          simp only [he] at h ⊢
          obtain ⟨v, st1, h1, h2⟩ := sb_bind_eq_some.1 h
          exact sb_bind_eq_some.2 ⟨v, st1, h1, entriesF_append ls' h2⟩
        | false =>
          simp only [he] at h ⊢
          obtain ⟨v, st1, h1, h2⟩ := sb_bind_eq_some.1 h
          refine sb_bind_eq_some.2 ⟨v, st1, h1, ?_⟩
          cases ls with
          | nil => simp [need] at h2
          | cons l' ls'' =>
            simp only [List.cons_append] at h2 ⊢
            by_cases hl' : (l' == lit "]}") = true
            · simp only [hl', ite_true, sb_pure_eq_some, Prod.mk.injEq] at h2 ⊢
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
              exact ⟨⟨rfl, rfl⟩, rfl⟩
            · simp only [hl', Bool.false_eq_true, ite_false] at h2
              simp [need] at h2

theorem entriesF_reads {anonH lzH : Handle} {ls0 : Lines} {tab tab' : Array HVal} {st st' : Store}
    (h : entriesF anonH lzH ls0 tab st = some ((tab', []), st')) (ls' : Lines) :
    entriesF anonH lzH (ls0 ++ ls') tab st = some ((tab', ls'), st') := by
  simpa using entriesF_append ls' h

def entriesPre (anonH lzH : Handle) : Lines → Array HVal → SB (Array HVal)
  | [], tab => pure tab
  | l :: ls, tab =>
    match rdEntryLine l with
    | some (e, true) => do
      let v ← entH anonH lzH tab e
      entriesPre anonH lzH ls (tab.push v)
    | _ => need none

theorem entriesPre_nil {anonH lzH : Handle} (tab : Array HVal) (st : Store) :
    entriesPre anonH lzH [] tab st = some (tab, st) := rfl

/-- **One more entry line with its comma**. -/
theorem entriesPre_snoc {anonH lzH : Handle} {l : List UInt8} {e : PEnt} {v : HVal}
    (he : rdEntryLine l = some (e, true)) :
    ∀ {pre : Lines} {tab tab1 : Array HVal} {st st1 st2 : Store},
      entriesPre anonH lzH pre tab st = some (tab1, st1) → entH anonH lzH tab1 e st1 = some (v, st2) →
      entriesPre anonH lzH (pre ++ [l]) tab st = some (tab1.push v, st2)
  | [], tab, tab1, st, st1, st2, h, hv => by
    simp only [entriesPre, sb_pure_eq_some] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.nil_append, entriesPre, he]
    rw [sb_bind_of hv]
    rfl
  | l' :: pre, tab, tab1, st, st1, st2, h, hv => by
    simp only [entriesPre] at h
    cases he' : rdEntryLine l' with
    | none => simp [he', need] at h
    | some p =>
      obtain ⟨e', c⟩ := p
      cases c with
      | false => simp [he', need] at h
      | true =>
        simp only [he'] at h
        obtain ⟨w, s1, h1, h2⟩ := sb_bind_eq_some.1 h
        simp only [List.cons_append, entriesPre, he']
        rw [sb_bind_of h1]
        exact entriesPre_snoc he h2 hv

/-- **The invariant read off**: after the entry lines `pre` (each with its comma) the one-pass reader goes on
from the table and the store they interned to. -/
theorem entriesF_pre {anonH lzH : Handle} (rest : Lines) :
    ∀ {pre : Lines} {tab tab1 : Array HVal} {st st1 : Store},
      entriesPre anonH lzH pre tab st = some (tab1, st1) →
      entriesF anonH lzH (pre ++ rest) tab st = entriesF anonH lzH rest tab1 st1
  | [], tab, tab1, st, st1, h => by
    simp only [entriesPre, sb_pure_eq_some] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | l :: pre, tab, tab1, st, st1, h => by
    simp only [entriesPre] at h
    cases he : rdEntryLine l with
    | none => simp [he, need] at h
    | some p =>
      obtain ⟨e, c⟩ := p
      cases c with
      | false => simp [he, need] at h
      | true =>
        simp only [he] at h
        obtain ⟨v, st2, h1, h2⟩ := sb_bind_eq_some.1 h
        rw [List.cons_append]
        simp only [entriesF, rdEntryLine_close he, Bool.false_eq_true, ite_false, he]
        rw [sb_bind_of h1]
        exact entriesF_pre rest h2

/-- The closing line `]}`. -/
theorem entriesF_close {anonH lzH : Handle} (rest : Lines) (tab : Array HVal) (st : Store) :
    entriesF anonH lzH (lit "]}" :: rest) tab st = some ((tab, rest), st) := by
  simp only [entriesF, beq_self_eq_true, ite_true]
  rfl

/-- An entry line with its comma: interned, then the reader goes on. -/
theorem entriesF_comma {anonH lzH : Handle} {l : List UInt8} {e : PEnt} {v : HVal} {tab : Array HVal}
    {st st1 : Store} (rest : Lines) (he : rdEntryLine l = some (e, true))
    (hv : entH anonH lzH tab e st = some (v, st1)) :
    entriesF anonH lzH (l :: rest) tab st = entriesF anonH lzH rest (tab.push v) st1 := by
  simp only [entriesF, rdEntryLine_close he, Bool.false_eq_true, ite_false, he]
  rw [sb_bind_of hv]

/-- The last entry line, without a comma: interned, then the closing line `]}`. -/
theorem entriesF_last {anonH lzH : Handle} {l : List UInt8} {e : PEnt} {v : HVal} {tab : Array HVal}
    {st st1 : Store} (rest : Lines) (he : rdEntryLine l = some (e, false))
    (hv : entH anonH lzH tab e st = some (v, st1)) :
    entriesF anonH lzH (l :: lit "]}" :: rest) tab st = some ((tab.push v, rest), st1) := by
  simp only [entriesF, rdEntryLine_close he, Bool.false_eq_true, ite_false, he]
  rw [sb_bind_of hv]
  simp only [beq_self_eq_true, ite_true]
  rfl

/-! ### The whole entry list of a blob -/

/-- **The entry lines of a blob** (without the closing `]}`): every line an entry, every line but the last with
its comma (the last may have one too, as M6's `rdEntries` allows), interned by `entH` in order. -/
def entriesL (anonH lzH : Handle) : Lines → Array HVal → SB (Array HVal)
  | [], tab => pure tab
  | l :: ls, tab =>
    match rdEntryLine l with
    | some (e, c) =>
      if c || ls.isEmpty then do
        let v ← entH anonH lzH tab e
        entriesL anonH lzH ls (tab.push v)
      else need none
    | none => need none

theorem entriesL_pre {anonH lzH : Handle} (es : Lines) :
    ∀ {pre : Lines} {tab tab1 : Array HVal} {st st1 : Store},
      entriesPre anonH lzH pre tab st = some (tab1, st1) →
      entriesL anonH lzH (pre ++ es) tab st = entriesL anonH lzH es tab1 st1
  | [], tab, tab1, st, st1, h => by
    simp only [entriesPre, sb_pure_eq_some] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | l :: pre, tab, tab1, st, st1, h => by
    simp only [entriesPre] at h
    cases he : rdEntryLine l with
    | none => simp [he, need] at h
    | some p =>
      obtain ⟨e, c⟩ := p
      cases c with
      | false => simp [he, need] at h
      | true =>
        simp only [he] at h
        obtain ⟨v, st2, h1, h2⟩ := sb_bind_eq_some.1 h
        simp only [List.cons_append, entriesL, he, Bool.true_or, ite_true]
        rw [sb_bind_of h1]
        exact entriesL_pre es h2

/-- The entry list from the invariant: the lines with commas only. -/
theorem entriesL_of_pre {anonH lzH : Handle} {pre : Lines} {tab tab1 : Array HVal} {st st1 : Store}
    (h : entriesPre anonH lzH pre tab st = some (tab1, st1)) :
    entriesL anonH lzH pre tab st = some (tab1, st1) := by
  have := entriesL_pre [] h
  rw [List.append_nil] at this
  rw [this]; rfl

/-- The entry list from the invariant and a last line (with or without its comma). -/
theorem entriesL_of_pre_last {anonH lzH : Handle} {pre : Lines} {l : List UInt8} {e : PEnt} {c : Bool}
    {v : HVal} {tab tab1 : Array HVal} {st st1 st2 : Store}
    (h : entriesPre anonH lzH pre tab st = some (tab1, st1)) (he : rdEntryLine l = some (e, c))
    (hv : entH anonH lzH tab1 e st1 = some (v, st2)) :
    entriesL anonH lzH (pre ++ [l]) tab st = some (tab1.push v, st2) := by
  rw [entriesL_pre [l] h]
  simp only [entriesL, he, List.isEmpty_nil, Bool.or_true, ite_true]
  rw [sb_bind_of hv]
  rfl

/-- **The entry list, then `]}`**: the one-pass reader reads it to the table and the store it interned. -/
theorem entriesF_L {anonH lzH : Handle} (rest : Lines) :
    ∀ {es : Lines} {tab tab' : Array HVal} {st st' : Store},
      entriesL anonH lzH es tab st = some (tab', st') →
      entriesF anonH lzH (es ++ lit "]}" :: rest) tab st = some ((tab', rest), st')
  | [], tab, tab', st, st', h => by
    simp only [entriesL, sb_pure_eq_some] at h
    obtain ⟨rfl, rfl⟩ := h
    exact entriesF_close rest tab st
  | l :: es, tab, tab', st, st', h => by
    simp only [entriesL] at h
    cases he : rdEntryLine l with
    | none => simp [he, need] at h
    | some p =>
      obtain ⟨e, c⟩ := p
      simp only [he] at h
      split at h
      · next hc =>
        obtain ⟨v, st1, h1, h2⟩ := sb_bind_eq_some.1 h
        cases c with
        | true =>
          rw [List.cons_append, entriesF_comma _ he h1]
          exact entriesF_L rest h2
        | false =>
          have hes : es = [] := by simpa using hc
          subst hes
          simp only [entriesL, sb_pure_eq_some] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact entriesF_last rest he h1
      · simp [need] at h

/-! ### M6's two-pass readers do not look past what they read -/

theorem rdEntries_append (ls' : Lines) :
    ∀ {ls : Lines} {es : List PEnt} {r : Lines},
      rdEntries ls = some (es, r) → rdEntries (ls ++ ls') = some (es, r ++ ls')
  | [], es, r, h => by simp [rdEntries] at h
  | l :: ls, es, r, h => by
    rw [List.cons_append]
    simp only [rdEntries] at h ⊢
    by_cases hl : (l == lit "]}") = true
    · simp only [hl, ite_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · simp only [hl, Bool.false_eq_true, ite_false] at h ⊢
      cases he : rdEntryLine l with
      | none => simp [he] at h
      | some p =>
        obtain ⟨e, more⟩ := p
        cases more with
        | true =>
          simp only [he] at h ⊢
          obtain ⟨⟨es1, r1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
          rw [rdEntries_append ls' h1]
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2 ⊢
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨rfl, rfl⟩
        | false =>
          simp only [he] at h ⊢
          cases ls with
          | nil => simp at h
          | cons l' ls'' =>
            simp only [List.cons_append] at h ⊢
            by_cases hl' : (l' == lit "]}") = true
            · simp only [hl', ite_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨rfl, rfl⟩
            · simp [hl'] at h

theorem rdBlob_append (ls' : Lines) {ls : Lines} {bl : PBlob} {r : Lines}
    (h : rdBlob ls = some (bl, r)) : rdBlob (ls ++ ls') = some (bl, r ++ ls') := by
  cases ls with
  | nil => simp [rdBlob] at h
  | cons l ls =>
    rw [List.cons_append]
    simp only [rdBlob, Option.bind_eq_bind] at h ⊢
    cases h1 : strip (lit "\x7b\"root\":") l with
    | none => simp [h1] at h
    | some xs =>
      simp only [h1, Option.bind_some] at h ⊢
      cases h2 : rdRef xs with
      | none => simp [h2] at h
      | some p =>
        obtain ⟨rr, xs1⟩ := p
        simp only [h2, Option.bind_some] at h ⊢
        cases h3 : strip (lit ",\"entries\":[") xs1 with
        | none => simp [h3] at h
        | some xs2 =>
          simp only [h3, Option.bind_some] at h ⊢
          split at h
          · next hemp =>
            simp only [hemp, ite_true]
            cases h4 : rdEntries ls with
            | none => simp [h4] at h
            | some q =>
              obtain ⟨es, r1⟩ := q
              simp only [h4, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [rdEntries_append ls' h4]
              rfl
          · simp at h

/-- **`Reads` from one run**: a reader that hands on what follows the lines it reads, and reads `ls0` exactly,
reads `ls0` whatever follows. -/
theorem reads_of_append {α : Type} {P : Lines → Option (α × Lines)}
    (hP : ∀ {ls r : Lines} {a : α} (ls' : Lines), P ls = some (a, r) → P (ls ++ ls') = some (a, r ++ ls'))
    {ls0 : Lines} {a : α} (h : P ls0 = some (a, [])) : Reads P ls0 a := by
  intro ls'
  simpa using hP ls' h

/-- **A blob, from the machine's one-pass facts** (`BlobRes`'s M6 part): the header line `l0` passes the
header strips with root `r`, the entry lines `es` intern by `entH` in order (every line but the last with its
comma) from `#[]` to `tab` on `st` → `st'`, the closing line is `]}` and the root's handle is `h`. -/
theorem blobF_reads {anonH lzH : Handle} {l0 xs xs1 : List UInt8} {r : PRef} {es : Lines}
    {tab : Array HVal} {st st' : Store} {h : Handle}
    (h1 : strip (lit "\x7b\"root\":") l0 = some xs) (h2 : rdRef xs = some (r, xs1))
    (h3 : strip (lit ",\"entries\":[") xs1 = some [])
    (hes : entriesL anonH lzH es #[] st = some (tab, st')) (hr : getEH tab r = some h) :
    ∃ bl, Reads rdBlob (l0 :: es ++ [lit "]}"]) bl ∧ blobH anonH lzH bl st = some (h, st') := by
  have hF : blobF anonH lzH (l0 :: es ++ [lit "]}"]) st = some ((h, []), st') := by
    have hE := entriesF_L [] hes
    rw [List.cons_append]
    simp only [blobF]
    rw [sb_bind_of (need_eq_some.2 ⟨h1, rfl⟩), sb_bind_of (need_eq_some.2 ⟨h2, rfl⟩),
      sb_bind_of (need_eq_some.2 ⟨h3, rfl⟩)]
    simp only [List.isEmpty_nil, ite_true]
    rw [sb_bind_of hE, sb_bind_of (need_eq_some.2 ⟨hr, rfl⟩)]
    rfl
  obtain ⟨bl, hbl, hbh⟩ := blobF_eq hF
  exact ⟨bl, reads_of_append (fun ls' h => rdBlob_append ls' h) hbl, hbh⟩

/-! ## 5. `Reads` glue for the op and dump readers -/

/-! ### More literals -/

theorem lit_root_hd : lit "\x7b\"root\":" = 123 :: lit "\"root\":" := by decide +kernel

theorem lit_name_hd : lit "\x7b\"name\":" = 123 :: lit "\"name\":" := by decide +kernel

theorem lit_tp_hd : lit "],\"typePins\":[" = 93 :: lit ",\"typePins\":[" := by decide +kernel

theorem lit_rbrack : lit "]" = [93] := by decide +kernel

theorem lit_tp_ne_comma : (lit "],\"typePins\":[" == lit ",") = false := by decide +kernel

theorem lit_close1_ne : (lit "}" == lit "},") = false := by decide +kernel

/-- `P fuel` reads exactly the lines `ls0` and gives `a`, whatever follows, with every fuel that covers the
lines (OpSpec's `ReadsOp ls0 o` is `ReadsF rdOp ls0 o`). -/
def ReadsF {α : Type} (P : Nat → Lines → Option (α × Lines)) (ls0 : Lines) (a : α) : Prop :=
  ∀ fuel, ls0.length ≤ fuel → ∀ ls', P fuel (ls0 ++ ls') = some (a, ls')

/-! ### Blobs: their first line starts with `{` -/

theorem rdBlob_head {l : List UInt8} {ls : Lines} {r : PBlob × Lines} (h : rdBlob (l :: ls) = some r) :
    ∃ l', l = 123 :: l' := by
  simp only [rdBlob, Option.bind_eq_bind] at h
  cases h1 : strip (lit "\x7b\"root\":") l with
  | none => simp [h1] at h
  | some xs =>
    rw [lit_root_hd] at h1
    exact strip_some_cons h1

/-! ### The proof blobs of an op object -/

theorem rdProofs_head {fuel : Nat} {l : List UInt8} {ls : Lines} {r : List PBlob × Lines}
    (h : rdProofs fuel (l :: ls) = some r) : (l == lit "],\"typePins\":[") = false := by
  cases fuel with
  | zero => simp [rdProofs] at h
  | succ n =>
    simp only [rdProofs, Option.bind_eq_bind] at h
    cases hb : rdBlob (l :: ls) with
    | none => simp [hb] at h
    | some q =>
      obtain ⟨l', rfl⟩ := rdBlob_head hb
      rw [lit_tp_hd]
      simp

theorem rdProofs_nil {fuel : Nat} : rdProofs fuel [] = none := by
  cases fuel <;> rfl

/-- The last proof blob, then `],"typePins":[`. -/
theorem rdProofs_last {lsb : Lines} {b : PBlob} (hb : Reads rdBlob lsb b) :
    ReadsF rdProofs (lsb ++ [lit "],\"typePins\":["]) [b] := by
  intro fuel hf ls'
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  simp only [rdProofs, Option.bind_eq_bind]
  rw [List.append_assoc, List.singleton_append, hb]
  simp only [Option.bind_some, lit_tp_ne_comma, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]

/-- A proof blob, then `,`, then more proof blobs. -/
theorem rdProofs_more {lsb rest : Lines} {b : PBlob} {bs : List PBlob} (hb : Reads rdBlob lsb b)
    (hr : ReadsF rdProofs rest bs) : ReadsF rdProofs (lsb ++ lit "," :: rest) (b :: bs) := by
  intro fuel hf ls'
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  simp only [rdProofs, Option.bind_eq_bind]
  rw [List.append_assoc, List.cons_append, hb]
  simp only [Option.bind_some, beq_self_eq_true, ite_true]
  rw [hr n (by simp at hf; omega) ls']
  rfl

def ProofsPre : Lines → List PBlob → Prop
  | pre, [] => pre = []
  | pre, b :: bs => ∃ lsb rest, pre = lsb ++ lit "," :: rest ∧ Reads rdBlob lsb b ∧ ProofsPre rest bs

/-- One more proof blob and its `,`. -/
theorem proofsPre_snoc {lsb : Lines} {b : PBlob} (hb : Reads rdBlob lsb b) :
    ∀ {bs : List PBlob} {pre : Lines}, ProofsPre pre bs → ProofsPre (pre ++ lsb ++ [lit ","]) (bs ++ [b])
  | [], pre, h => by
    simp only [ProofsPre] at h
    subst h
    exact ⟨lsb, [], by simp, hb, rfl⟩
  | b' :: bs, pre, h => by
    obtain ⟨lsb', rest, rfl, hb', hr⟩ := h
    exact ⟨lsb', rest ++ lsb ++ [lit ","], by simp, hb', proofsPre_snoc hb hr⟩

theorem proofs_reads {lsb : Lines} {b : PBlob} (hb : Reads rdBlob lsb b) :
    ∀ {bs : List PBlob} {pre : Lines}, ProofsPre pre bs →
      ReadsF rdProofs (pre ++ lsb ++ [lit "],\"typePins\":["]) (bs ++ [b])
  | [], pre, h => by
    simp only [ProofsPre] at h
    subst h
    simpa using rdProofs_last hb
  | b' :: bs, pre, h => by
    obtain ⟨lsb', rest, rfl, hb', hr⟩ := h
    have := rdProofs_more hb' (proofs_reads hb hr)
    simpa using this

/-- **The proofs part of an op object**: `,"proofs":[`, then either `],"typePins":[` at once (no proofs), or
the proof blobs with `,` lines between them and `],"typePins":[`. -/
def ProofsLines (ls : Lines) (bs : List PBlob) : Prop :=
  (ls = [lit ",\"proofs\":[", lit "],\"typePins\":["] ∧ bs = []) ∨
    ∃ pre lsb b bs0, ls = lit ",\"proofs\":[" :: (pre ++ lsb ++ [lit "],\"typePins\":["]) ∧
      ProofsPre pre bs0 ∧ Reads rdBlob lsb b ∧ bs = bs0 ++ [b]

/-! ### The type pins of an op object -/

theorem rdStrLine_name_head {l : List UInt8} {s : String}
    (h : rdStrLine "\x7b\"name\":" ",\"type\":" l = some s) : (l == lit "]") = false := by
  simp only [rdStrLine, Option.bind_eq_bind] at h
  cases h1 : strip (lit "\x7b\"name\":") l with
  | none => simp [h1] at h
  | some xs =>
    rw [lit_name_hd] at h1
    obtain ⟨l', rfl⟩ := strip_some_cons h1
    rw [lit_rbrack]
    simp

theorem rdTypePins_head {fuel : Nat} {l : List UInt8} {ls : Lines} {r : List (String × PBlob) × Lines}
    (h : rdTypePins fuel (l :: ls) = some r) : (l == lit "]") = false := by
  cases fuel with
  | zero => simp [rdTypePins] at h
  | succ n =>
    simp only [rdTypePins, Option.bind_eq_bind] at h
    cases hs : rdStrLine "\x7b\"name\":" ",\"type\":" l with
    | none => simp [hs] at h
    | some s => exact rdStrLine_name_head hs

theorem rdTypePins_nil {fuel : Nat} : rdTypePins fuel [] = none := by
  cases fuel <;> rfl

/-- The last type pin, then `}` and `]`. -/
theorem rdTypePins_last {l : List UInt8} {s : String} {lsb : Lines} {b : PBlob}
    (hl : rdStrLine "\x7b\"name\":" ",\"type\":" l = some s) (hb : Reads rdBlob lsb b) :
    ReadsF rdTypePins (l :: lsb ++ [lit "}", lit "]"]) [(s, b)] := by
  intro fuel hf ls'
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  simp only [List.cons_append, rdTypePins, Option.bind_eq_bind, hl, Option.bind_some]
  rw [List.append_assoc, show [lit "}", lit "]"] ++ ls' = lit "}" :: lit "]" :: ls' from rfl, hb]
  simp only [Option.bind_some, lit_close1_ne, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]

/-- A type pin, then `},`, then more type pins. -/
theorem rdTypePins_more {l : List UInt8} {s : String} {lsb rest : Lines} {b : PBlob}
    {ps : List (String × PBlob)} (hl : rdStrLine "\x7b\"name\":" ",\"type\":" l = some s)
    (hb : Reads rdBlob lsb b) (hr : ReadsF rdTypePins rest ps) :
    ReadsF rdTypePins (l :: lsb ++ lit "}," :: rest) ((s, b) :: ps) := by
  intro fuel hf ls'
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  simp only [List.cons_append, rdTypePins, Option.bind_eq_bind, hl, Option.bind_some]
  rw [List.append_assoc, List.cons_append, hb]
  simp only [Option.bind_some, beq_self_eq_true, ite_true]
  rw [hr n (by simp at hf; omega) ls']
  rfl

def TypePinsPre : Lines → List (String × PBlob) → Prop
  | pre, [] => pre = []
  | pre, (s, b) :: ps => ∃ l lsb rest, pre = l :: lsb ++ lit "}," :: rest ∧
      rdStrLine "\x7b\"name\":" ",\"type\":" l = some s ∧ Reads rdBlob lsb b ∧ TypePinsPre rest ps

/-- One more type pin and its `},`. -/
theorem typePinsPre_snoc {l : List UInt8} {s : String} {lsb : Lines} {b : PBlob}
    (hl : rdStrLine "\x7b\"name\":" ",\"type\":" l = some s) (hb : Reads rdBlob lsb b) :
    ∀ {ps : List (String × PBlob)} {pre : Lines}, TypePinsPre pre ps →
      TypePinsPre (pre ++ l :: lsb ++ [lit "},"]) (ps ++ [(s, b)])
  | [], pre, h => by
    simp only [TypePinsPre] at h
    subst h
    exact ⟨l, lsb, [], by simp, hl, hb, rfl⟩
  | (s', b') :: ps, pre, h => by
    obtain ⟨l', lsb', rest, rfl, hl', hb', hr⟩ := h
    exact ⟨l', lsb', rest ++ l :: lsb ++ [lit "},"], by simp, hl', hb', typePinsPre_snoc hl hb hr⟩

theorem typePins_reads {l : List UInt8} {s : String} {lsb : Lines} {b : PBlob}
    (hl : rdStrLine "\x7b\"name\":" ",\"type\":" l = some s) (hb : Reads rdBlob lsb b) :
    ∀ {ps : List (String × PBlob)} {pre : Lines}, TypePinsPre pre ps →
      ReadsF rdTypePins (pre ++ l :: lsb ++ [lit "}", lit "]"]) (ps ++ [(s, b)])
  | [], pre, h => by
    simp only [TypePinsPre] at h
    subst h
    simpa using rdTypePins_last hl hb
  | (s', b') :: ps, pre, h => by
    obtain ⟨l', lsb', rest, rfl, hl', hb', hr⟩ := h
    have := rdTypePins_more hl' hb' (typePins_reads hl hb hr)
    simpa using this

/-- **The type-pin part of an op object**: `]` at once (no type pins), or the type pins with `},` lines between
them, then `}` and `]`. -/
def TypePinsLines (ls : Lines) (ps : List (String × PBlob)) : Prop :=
  (ls = [lit "]"] ∧ ps = []) ∨
    ∃ pre l lsb s b ps0, ls = pre ++ l :: lsb ++ [lit "}", lit "]"] ∧ TypePinsPre pre ps0 ∧
      rdStrLine "\x7b\"name\":" ",\"type\":" l = some s ∧ Reads rdBlob lsb b ∧ ps = ps0 ++ [(s, b)]

/-! ### One op object -/

/-- The proofs part read, by its first lines: none at once, or a first proof line that is not
`],"typePins":[` and the proof blobs read from it. -/
theorem proofsLines_cases {ls : Lines} {bs : List PBlob} (h : ProofsLines ls bs) {fuel : Nat}
    (hf : ls.length ≤ fuel) (rest : Lines) :
    (ls = [lit ",\"proofs\":[", lit "],\"typePins\":["] ∧ bs = []) ∨
      ∃ l' Y, ls ++ rest = lit ",\"proofs\":[" :: l' :: Y ∧ (l' == lit "],\"typePins\":[") = false ∧
        rdProofs fuel (l' :: Y) = some (bs, rest) := by
  rcases h with h0 | ⟨pre, lsb, b, bs0, rfl, hp, hb, rfl⟩
  · exact Or.inl h0
  · right
    have hR := proofs_reads hb hp fuel (by simp at hf ⊢; omega) rest
    generalize hX : pre ++ lsb ++ [lit "],\"typePins\":["] ++ rest = X at hR
    cases X with
    | nil => simp [rdProofs_nil] at hR
    | cons l' Y => exact ⟨l', Y, by rw [List.cons_append, hX], rdProofs_head hR, hR⟩

/-- The type-pin part read, by its first line: `]` at once, or a first line that is not `]` and the type
pins read from it. -/
theorem tpsLines_cases {ls : Lines} {ps : List (String × PBlob)} (h : TypePinsLines ls ps) {fuel : Nat}
    (hf : ls.length ≤ fuel) (rest : Lines) :
    (ls = [lit "]"] ∧ ps = []) ∨
      ∃ l'' Z, ls ++ rest = l'' :: Z ∧ (l'' == lit "]") = false ∧ rdTypePins fuel (l'' :: Z) = some (ps, rest) := by
  rcases h with h0 | ⟨pre, l, lsb, s, b, ps0, rfl, hp, hl, hb, rfl⟩
  · exact Or.inl h0
  · right
    have hR := typePins_reads hl hb hp fuel hf rest
    generalize hX : pre ++ l :: lsb ++ [lit "}", lit "]"] ++ rest = X at hR
    cases X with
    | nil => simp [rdTypePins_nil] at hR
    | cons l'' Z => exact ⟨l'', Z, rfl, rdTypePins_head hR, hR⟩

/-- **One op object**: the header lines, the
pin blob, the proofs part and the type-pin part. -/
theorem rdOp_reads {l1 l2 l3 : List UInt8} {op s2 s3 : String} {lsPin lsPr lsTp : Lines} {pin : PBlob}
    {proofs : List PBlob} {tps : List (String × PBlob)}
    (h1 : rdStrLine "\"op\":" "," l1 = some op) (h2 : rdStrLine "\"pinName\":" "," l2 = some s2)
    (h3 : rdStrLine "\"proofsName\":" "," l3 = some s3) (hpin : Reads rdBlob lsPin pin)
    (hpr : ProofsLines lsPr proofs) (htp : TypePinsLines lsTp tps) :
    ReadsF rdOp (lit "\x7b" :: l1 :: l2 :: l3 :: lit "\"pin\":" :: (lsPin ++ lsPr ++ lsTp))
      ⟨op, pin, proofs, tps⟩ := by
  intro fuel hf ls'
  simp only [List.length_cons, List.length_append] at hf
  rw [show (lit "\x7b" :: l1 :: l2 :: l3 :: lit "\"pin\":" :: (lsPin ++ lsPr ++ lsTp)) ++ ls' =
    lit "\x7b" :: l1 :: l2 :: l3 :: lit "\"pin\":" :: (lsPin ++ (lsPr ++ (lsTp ++ ls'))) by simp]
  simp only [rdOp, bne_self_eq_false, Bool.false_eq_true, ite_false, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, h1, h2, h3]
  rw [hpin]
  simp only [Option.bind_some]
  rcases proofsLines_cases hpr (fuel := fuel) (by omega) (lsTp ++ ls') with ⟨rfl, rfl⟩ | ⟨l', Y, hY, hl', hR⟩
  · simp only [List.cons_append, List.nil_append, beq_self_eq_true, ite_true]
    rcases tpsLines_cases htp (fuel := fuel) (by omega) ls' with ⟨rfl, rfl⟩ | ⟨l'', Z, hZ, hl'', hT⟩
    · simp only [List.cons_append, List.nil_append, beq_self_eq_true, ite_true]
    · rw [hZ]
      simp only [hl'', Bool.false_eq_true, ite_false]
      rw [hT]
      rfl
  · rw [hY]
    simp only [beq_self_eq_true, ite_true, hl', Bool.false_eq_true, ite_false]
    rw [hR]
    simp only [Option.bind_some]
    rcases tpsLines_cases htp (fuel := fuel) (by omega) ls' with ⟨rfl, rfl⟩ | ⟨l'', Z, hZ, hl'', hT⟩
    · simp only [List.cons_append, List.nil_append, beq_self_eq_true, ite_true]
    · rw [hZ]
      simp only [hl'', Bool.false_eq_true, ite_false]
      rw [hT]
      rfl

/-! ### The op objects of a dump, to the slice's end -/

/-- `rdOps` reads exactly the lines `ls` (to the slice's end) to `os`, with every fuel that covers them. -/
def ReadsOps (ls : Lines) (os : List POp) : Prop := ∀ fuel, ls.length ≤ fuel → rdOps fuel ls = some os

/-- The last op object, then `}`, `]`, `}` and the slice's end. -/
theorem rdOps_last {lso : Lines} {o : POp} (ho : ReadsF rdOp lso o) :
    ReadsOps (lso ++ [lit "}", lit "]", lit "}"]) [o] := by
  intro fuel hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  simp only [rdOps, Option.bind_eq_bind]
  rw [ho (n + 1) (by simp at hf; omega)]
  simp only [Option.bind_some, lit_close1_ne, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]

/-- An op object, then `},`, then more op objects. -/
theorem rdOps_more {lso rest : Lines} {o : POp} {os : List POp} (ho : ReadsF rdOp lso o)
    (hr : ReadsOps rest os) : ReadsOps (lso ++ lit "}," :: rest) (o :: os) := by
  intro fuel hf
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  simp only [rdOps, Option.bind_eq_bind]
  rw [ho (n + 1) (by simp at hf; omega)]
  simp only [Option.bind_some, beq_self_eq_true, ite_true]
  rw [hr n (by simp at hf; omega)]
  rfl

def OpsPre : Lines → List POp → Prop
  | pre, [] => pre = []
  | pre, o :: os => ∃ lso rest, pre = lso ++ lit "}," :: rest ∧ ReadsF rdOp lso o ∧ OpsPre rest os

theorem opsPre_nil : OpsPre [] [] := rfl

/-- One more op object and its `},`. -/
theorem opsPre_snoc {lso : Lines} {o : POp} (ho : ReadsF rdOp lso o) :
    ∀ {os : List POp} {pre : Lines}, OpsPre pre os → OpsPre (pre ++ lso ++ [lit "},"]) (os ++ [o])
  | [], pre, h => by
    simp only [OpsPre] at h
    subst h
    exact ⟨lso, [], by simp, ho, rfl⟩
  | o' :: os, pre, h => by
    obtain ⟨lso', rest, rfl, ho', hr⟩ := h
    exact ⟨lso', rest ++ lso ++ [lit "},"], by simp, ho', opsPre_snoc ho hr⟩

theorem ops_reads {lso : Lines} {o : POp} (ho : ReadsF rdOp lso o) :
    ∀ {os : List POp} {pre : Lines}, OpsPre pre os →
      ReadsOps (pre ++ lso ++ [lit "}", lit "]", lit "}"]) (os ++ [o])
  | [], pre, h => by
    simp only [OpsPre] at h
    subst h
    simpa using rdOps_last ho
  | o' :: os, pre, h => by
    obtain ⟨lso', rest, rfl, ho', hr⟩ := h
    have := rdOps_more ho' (ops_reads ho hr)
    simpa using this

/-! ### The header and the whole dump -/

/-- The toolchain the header lines give: the first line of the form `"toolchain":STR,`. -/
def hdrTc : Option String → Lines → Option String
  | tc, [] => tc
  | tc, l :: ls => hdrTc (match tc with | some _ => tc | none => rdStrLine "\"toolchain\":" "," l) ls

theorem hdrTc_some (t : String) : ∀ hdr : Lines, hdrTc (some t) hdr = some t
  | [] => rfl
  | _ :: hdr => hdrTc_some t hdr

/-- **The header lines, then `"ops":[`**. -/
theorem rdHeader_eq (rest : Lines) :
    ∀ {hdr : Lines} {tc : Option String}, (∀ l ∈ hdr, (l == lit "\"ops\":[") = false) →
      rdHeader tc (hdr ++ lit "\"ops\":[" :: rest) = some (hdrTc tc hdr, rest)
  | [], tc, _ => by
    simp only [List.nil_append, rdHeader, beq_self_eq_true, ite_true, hdrTc]
  | l :: hdr, tc, h => by
    have hl := h l List.mem_cons_self
    have hr : ∀ l' ∈ hdr, (l' == lit "\"ops\":[") = false := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp only [List.cons_append, rdHeader, hl, Bool.false_eq_true, ite_false, hdrTc]
    cases tc with
    | some t => exact rdHeader_eq rest hr
    | none => exact rdHeader_eq rest hr

/-- **The whole dump on its lines**: `{`, the format line, the header lines, `"ops":[`, the op objects. -/
theorem dumpOfLines_eq {hdr ops : Lines} (hh : ∀ l ∈ hdr, (l == lit "\"ops\":[") = false) {tc : String}
    {os : List POp} (htc : hdrTc none hdr = some tc) (hos : ReadsOps ops os) :
    dumpOfLines (lit "\x7b" :: lit "\"format\":\"con-leche-natop-pins/4\"," :: (hdr ++ lit "\"ops\":[" :: ops)) =
      some ⟨tc, os⟩ := by
  simp only [dumpOfLines, bne_self_eq_false, Bool.false_eq_true, ite_false, Option.pure_def,
    Option.bind_eq_bind]
  rw [rdHeader_eq ops hh]
  simp only [Option.bind_some, htc]
  rw [hos (ops.length + 1) (by omega)]
  rfl

/-- **`pn_dump`'s scan, from the lines it read**: the slice's bytes `D` are whole lines of the dump's form,
read to the slice's end. -/
theorem scanDumpL_reads {D T : List (BitVec 8)} {hdr ops : Lines}
    (hL : LinesAt (D ++ T) D.length
      (lit "\x7b" :: lit "\"format\":\"con-leche-natop-pins/4\"," :: (hdr ++ lit "\"ops\":[" :: ops)))
    (hh : ∀ l ∈ hdr, (l == lit "\"ops\":[") = false) {tc : String} {os : List POp}
    (htc : hdrTc none hdr = some tc) (hos : ReadsOps ops os) :
    scanDumpL (F1.bytesU D) = some ⟨tc, os⟩ := by
  rw [scanDumpL_linesAt hL, dumpOfLines_eq hh htc hos]

end ConLecheX86.Prove.Pins
