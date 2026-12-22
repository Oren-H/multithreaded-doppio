module

public import ConLecheX86.M6.PinsLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Pins

/-- **The entry lines, one pass**: per line, scan it (`rdEntryLine`), then check and intern it (`entH`);
`]}` ends the blob. The last entry (no comma) is interned before its closing line is read. -/
def entriesF (anonH lzH : Handle) : Lines → Array HVal → SB (Array HVal × Lines)
  | [], _ => need none
  | l :: ls, tab =>
    if l == lit "]}" then pure (tab, ls)
    else
      match rdEntryLine l with
      | some (e, true) => do
        let v ← entH anonH lzH tab e
        entriesF anonH lzH ls (tab.push v)
      | some (e, false) => do
        let v ← entH anonH lzH tab e
        match ls with
        | l' :: ls' => if l' == lit "]}" then pure (tab.push v, ls') else need none
        | [] => need none
      | none => need none

/-- **A blob, one pass**: its header line, its entries (`entriesF`), its root. -/
def blobF (anonH lzH : Handle) : Lines → SB (Handle × Lines)
  | [] => need none
  | l :: ls => do
    let xs ← need (strip (lit "\x7b\"root\":") l)
    let (r, xs) ← need (rdRef xs)
    let xs ← need (strip (lit ",\"entries\":[") xs)
    if xs.isEmpty then do
      let (tab, ls) ← entriesF anonH lzH ls #[]
      let h ← need (getEH tab r)
      pure (h, ls)
    else need none

theorem tabH_append {anonH lzH : Handle} :
    ∀ {es : List PEnt} {tab : Array HVal} {e : PEnt} {v : HVal} {st st1 st' : Store} {tab' : Array HVal},
      tabH anonH lzH tab es st = some (tab', st1) → entH anonH lzH tab' e st1 = some (v, st') →
      tabH anonH lzH tab (es ++ [e]) st = some (tab'.push v, st')
  | [], tab, e, v, st, st1, st', tab', h1, h2 => by
    simp only [tabH, sb_pure_eq_some] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [List.nil_append, tabH]
    exact sb_bind_eq_some.2 ⟨v, st', h2, sb_pure_eq_some.2 ⟨rfl, rfl⟩⟩
  | x :: es, tab, e, v, st, st1, st', tab', h1, h2 => by
    simp only [tabH] at h1
    obtain ⟨w, s1, hw, hr⟩ := sb_bind_eq_some.1 h1
    simp only [List.cons_append, tabH]
    exact sb_bind_eq_some.2 ⟨w, s1, hw, tabH_append hr h2⟩

/-- **The entries, one pass = two passes**: on success, `rdEntries` reads the same lines and `tabH` interns
the same table into the same store. -/
theorem entriesF_eq {anonH lzH : Handle} :
    ∀ {ls : Lines} {tab tab' : Array HVal} {rest : Lines} {st st' : Store},
      entriesF anonH lzH ls tab st = some ((tab', rest), st') →
      ∃ es, rdEntries ls = some (es, rest) ∧ tabH anonH lzH tab es st = some (tab', st')
  | [], tab, tab', rest, st, st', h => by
    simp [entriesF, need] at h
  | l :: ls, tab, tab', rest, st, st', h => by
    unfold entriesF at h
    by_cases hl : (l == lit "]}") = true
    · simp only [hl, if_true, sb_pure_eq_some, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨[], ?_, ?_⟩
      · simp [rdEntries, hl]
      · simp [tabH, sb_pure_eq_some]
    · simp only [hl, Bool.false_eq_true, if_false] at h
      cases he : rdEntryLine l with
      | none => simp [he, need] at h
      | some p =>
        obtain ⟨e, more⟩ := p
        cases more with
        | true =>
          simp only [he] at h
          obtain ⟨v, st1, h1, h2⟩ := sb_bind_eq_some.1 h
          obtain ⟨es, hes, ht⟩ := entriesF_eq h2
          refine ⟨e :: es, ?_, ?_⟩
          · simp [rdEntries, hl, he, hes]
          · simp only [tabH]
            exact sb_bind_eq_some.2 ⟨v, st1, h1, ht⟩
        | false =>
          simp only [he] at h
          obtain ⟨v, st1, h1, h2⟩ := sb_bind_eq_some.1 h
          cases ls with
          | nil => simp [need] at h2
          | cons l' ls' =>
            simp only at h2
            by_cases hl' : (l' == lit "]}") = true
            · simp only [hl', if_true, sb_pure_eq_some, Prod.mk.injEq] at h2
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
              refine ⟨[e], ?_, ?_⟩
              · simp [rdEntries, hl, he, hl']
              · simp only [tabH]
                exact sb_bind_eq_some.2 ⟨v, _, h1, by simp [tabH, sb_pure_eq_some]⟩
            · simp only [hl', Bool.false_eq_true, if_false] at h2
              simp [need] at h2

/-- **A blob, one pass = two passes**: on success, `rdBlob` reads the same lines and `blobH` gives the same
handle and the same store. -/
theorem blobF_eq {anonH lzH : Handle} {ls rest : Lines} {h : Handle} {st st' : Store}
    (hb : blobF anonH lzH ls st = some ((h, rest), st')) :
    ∃ bl, rdBlob ls = some (bl, rest) ∧ blobH anonH lzH bl st = some (h, st') := by
  cases ls with
  | nil => simp [blobF, need] at hb
  | cons l ls =>
    simp only [blobF] at hb
    obtain ⟨xs, s0, h0, hb1⟩ := sb_bind_eq_some.1 hb
    obtain ⟨hxs, rfl⟩ := need_eq_some.1 h0
    obtain ⟨⟨r, xs1⟩, s1, h1, hb2⟩ := sb_bind_eq_some.1 hb1
    obtain ⟨hr, rfl⟩ := need_eq_some.1 h1
    obtain ⟨xs2, s2, h2, hb3⟩ := sb_bind_eq_some.1 hb2
    obtain ⟨hxs2, rfl⟩ := need_eq_some.1 h2
    split at hb3
    · next hemp =>
      obtain ⟨⟨tab, ls1⟩, s3, h3, hb4⟩ := sb_bind_eq_some.1 hb3
      obtain ⟨h', s4, h4, hb5⟩ := sb_bind_eq_some.1 hb4
      obtain ⟨hg, rfl⟩ := need_eq_some.1 h4
      simp only [sb_pure_eq_some, Prod.mk.injEq] at hb5
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb5
      obtain ⟨es, hes, ht⟩ := entriesF_eq h3
      dsimp only at hxs2 hg
      refine ⟨⟨r, es⟩, ?_, ?_⟩
      · simp only [rdBlob, hxs, hr, hxs2, hemp, hes, Option.bind_eq_bind, Option.bind_some, if_true,
          Option.pure_def]
      · unfold blobH
        exact sb_bind_eq_some.2 ⟨tab, _, ht, need_eq_some.2 ⟨hg, rfl⟩⟩
    · simp [need] at hb3

end ConLecheX86.Link
