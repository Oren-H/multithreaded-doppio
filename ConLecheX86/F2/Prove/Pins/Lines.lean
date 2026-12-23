import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Pins.Lines

open Kraken.X64

open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Pins
open_if_ns ConLecheX86.Prove.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Pins

/-! ## The literals the lemmas test against -/

/-! ## 1. Lines from bytes -/

/-! ## 2. M6's line splitter on whole lines -/

/-! ## 3. An entry line: the entry at its front, then the end test -/

/-! ## 4. The one-pass readers do not look past what they read -/

/-! ### The general form: what follows the lines read is handed on -/

/-- **`entriesF` does not look past the lines it reads**: on success with the lines `rest` left, the same lines
followed by `ls'` read the same way and leave `rest ++ ls'`. -/
theorem entriesF_append {anonH lzH : Handle} (ls' : Lines) :
    ∀ {ls : Lines} {tab tab' : Array HVal} {rest : Lines} {st st' : Store},
      entriesFF2 anonH lzH ls tab st = some ((tab', rest), st') →
      entriesFF2 anonH lzH (ls ++ ls') tab st = some ((tab', rest ++ ls'), st')
  | [], tab, tab', rest, st, st', h => by
    simp [entriesFF2, need] at h
  | l :: ls, tab, tab', rest, st, st', h => by
    rw [List.cons_append]
    simp only [entriesFF2] at h ⊢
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

noncomputable def entriesPre (anonH lzH : Handle) : Lines → Array HVal → SB (Array HVal)
  | [], tab => pure tab
  | l :: ls, tab =>
    match rdEntryLine l with
    | some (e, true) => do
      let v ← entHMkF2 anonH lzH tab e
      entriesPre anonH lzH ls (tab.push v)
    | _ => need none

/-- **One more entry line with its comma**. -/
theorem entriesPre_snoc {anonH lzH : Handle} {l : List UInt8} {e : PEnt} {v : HVal}
    (he : rdEntryLine l = some (e, true)) :
    ∀ {pre : Lines} {tab tab1 : Array HVal} {st st1 st2 : Store},
      entriesPre anonH lzH pre tab st = some (tab1, st1) → entHMkF2 anonH lzH tab1 e st1 = some (v, st2) →
      entriesPre anonH lzH (pre ++ [l]) tab st = some (tab1.push v, st2)
  | [], tab, tab1, st, st1, st2, h, hv => by
    simp only [entriesPre, sb_pure_eq_some] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.nil_append, entriesPre, he]
    rw [ConLecheX86.Prove.Pins.sb_bind_of hv]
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
        rw [ConLecheX86.Prove.Pins.sb_bind_of h1]
        exact entriesPre_snoc he h2 hv

/-- **The invariant read off**: after the entry lines `pre` (each with its comma) the one-pass reader goes on
from the table and the store they interned to. -/
theorem entriesF_pre {anonH lzH : Handle} (rest : Lines) :
    ∀ {pre : Lines} {tab tab1 : Array HVal} {st st1 : Store},
      entriesPre anonH lzH pre tab st = some (tab1, st1) →
      entriesFF2 anonH lzH (pre ++ rest) tab st = entriesFF2 anonH lzH rest tab1 st1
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
        simp only [entriesFF2, ConLecheX86.Prove.Pins.rdEntryLine_close he, Bool.false_eq_true, ite_false, he]
        rw [ConLecheX86.Prove.Pins.sb_bind_of h1]
        exact entriesF_pre rest h2

/-- The closing line `]}`. -/
theorem entriesF_close {anonH lzH : Handle} (rest : Lines) (tab : Array HVal) (st : Store) :
    entriesFF2 anonH lzH (lit "]}" :: rest) tab st = some ((tab, rest), st) := by
  simp only [entriesFF2, beq_self_eq_true, ite_true]
  rfl

/-- An entry line with its comma: interned, then the reader goes on. -/
theorem entriesF_comma {anonH lzH : Handle} {l : List UInt8} {e : PEnt} {v : HVal} {tab : Array HVal}
    {st st1 : Store} (rest : Lines) (he : rdEntryLine l = some (e, true))
    (hv : entHMkF2 anonH lzH tab e st = some (v, st1)) :
    entriesFF2 anonH lzH (l :: rest) tab st = entriesFF2 anonH lzH rest (tab.push v) st1 := by
  simp only [entriesFF2, ConLecheX86.Prove.Pins.rdEntryLine_close he, Bool.false_eq_true, ite_false, he]
  rw [ConLecheX86.Prove.Pins.sb_bind_of hv]

/-- The last entry line, without a comma: interned, then the closing line `]}`. -/
theorem entriesF_last {anonH lzH : Handle} {l : List UInt8} {e : PEnt} {v : HVal} {tab : Array HVal}
    {st st1 : Store} (rest : Lines) (he : rdEntryLine l = some (e, false))
    (hv : entHMkF2 anonH lzH tab e st = some (v, st1)) :
    entriesFF2 anonH lzH (l :: lit "]}" :: rest) tab st = some ((tab.push v, rest), st1) := by
  simp only [entriesFF2, ConLecheX86.Prove.Pins.rdEntryLine_close he, Bool.false_eq_true, ite_false, he]
  rw [ConLecheX86.Prove.Pins.sb_bind_of hv]
  simp only [beq_self_eq_true, ite_true]
  rfl

/-! ### The whole entry list of a blob -/

/-- **The entry lines of a blob** (without the closing `]}`): every line an entry, every line but the last with
its comma (the last may have one too, as M6's `rdEntries` allows), interned by `entH` in order. -/
noncomputable def entriesL (anonH lzH : Handle) : Lines → Array HVal → SB (Array HVal)
  | [], tab => pure tab
  | l :: ls, tab =>
    match rdEntryLine l with
    | some (e, c) =>
      if c || ls.isEmpty then do
        let v ← entHMkF2 anonH lzH tab e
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
        rw [ConLecheX86.Prove.Pins.sb_bind_of h1]
        exact entriesL_pre es h2

/-- The entry list from the invariant and a last line (with or without its comma). -/
theorem entriesL_of_pre_last {anonH lzH : Handle} {pre : Lines} {l : List UInt8} {e : PEnt} {c : Bool}
    {v : HVal} {tab tab1 : Array HVal} {st st1 st2 : Store}
    (h : entriesPre anonH lzH pre tab st = some (tab1, st1)) (he : rdEntryLine l = some (e, c))
    (hv : entHMkF2 anonH lzH tab1 e st1 = some (v, st2)) :
    entriesL anonH lzH (pre ++ [l]) tab st = some (tab1.push v, st2) := by
  rw [entriesL_pre [l] h]
  simp only [entriesL, he, List.isEmpty_nil, Bool.or_true, ite_true]
  rw [ConLecheX86.Prove.Pins.sb_bind_of hv]
  rfl

/-- **The entry list, then `]}`**: the one-pass reader reads it to the table and the store it interned. -/
theorem entriesF_L {anonH lzH : Handle} (rest : Lines) :
    ∀ {es : Lines} {tab tab' : Array HVal} {st st' : Store},
      entriesL anonH lzH es tab st = some (tab', st') →
      entriesFF2 anonH lzH (es ++ lit "]}" :: rest) tab st = some ((tab', rest), st')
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

/-- **A blob, from the machine's one-pass facts** (`BlobRes`'s M6 part): the header line `l0` passes the
header strips with root `r`, the entry lines `es` intern by `entH` in order (every line but the last with its
comma) from `#[]` to `tab` on `st` → `st'`, the closing line is `]}` and the root's handle is `h`. -/
theorem blobF_reads {anonH lzH : Handle} {l0 xs xs1 : List UInt8} {r : PRef} {es : Lines}
    {tab : Array HVal} {st st' : Store} {h : Handle}
    (h1 : strip (lit "\x7b\"root\":") l0 = some xs) (h2 : rdRef xs = some (r, xs1))
    (h3 : strip (lit ",\"entries\":[") xs1 = some [])
    (hes : entriesL anonH lzH es #[] st = some (tab, st')) (hr : getEH tab r = some h) :
    ∃ bl, Reads rdBlob (l0 :: es ++ [lit "]}"]) bl ∧ blobHF2 anonH lzH bl st = some (h, st') := by
  have hF : blobFF2 anonH lzH (l0 :: es ++ [lit "]}"]) st = some ((h, []), st') := by
    have hE := entriesF_L [] hes
    rw [List.cons_append]
    simp only [blobFF2]
    rw [ConLecheX86.Prove.Pins.sb_bind_of (need_eq_some.2 ⟨h1, rfl⟩), ConLecheX86.Prove.Pins.sb_bind_of (need_eq_some.2 ⟨h2, rfl⟩),
      ConLecheX86.Prove.Pins.sb_bind_of (need_eq_some.2 ⟨h3, rfl⟩)]
    simp only [List.isEmpty_nil, ite_true]
    rw [ConLecheX86.Prove.Pins.sb_bind_of hE, ConLecheX86.Prove.Pins.sb_bind_of (need_eq_some.2 ⟨hr, rfl⟩)]
    rfl
  obtain ⟨bl, hbl, hbh⟩ := blobF_eqF2 hF
  exact ⟨bl, ConLecheX86.Prove.Pins.reads_of_append (fun ls' h => ConLecheX86.Prove.Pins.rdBlob_append ls' h) hbl, hbh⟩

/-! ## 5. `Reads` glue for the op and dump readers -/

/-! ### More literals -/

/-! ### Blobs: their first line starts with `{` -/

/-! ### The proof blobs of an op object -/

/-! ### The type pins of an op object -/

/-! ### One op object -/

/-! ### The op objects of a dump, to the slice's end -/

/-! ### The header and the whole dump -/

end ConLecheX86.F2.Prove.Pins
