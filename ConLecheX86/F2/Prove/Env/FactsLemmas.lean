import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.Env.FactsLemmas

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Kept ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.FactsOk

namespace ConLecheX86.F2.Prove.Env.FactsOk

open ConLecheX86.F2.Prove.Env (EnvRep nw)

section Rep
variable {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg}

/-- A name node with a zero name word is not found. -/
theorem findH_of_zero (hr : EnvRep st (EnvV.ofT E wk) img e) {h : Handle} (hn : IsN st h)
    (hw : nw img.us h = 0) : E.findH st h = none := by
  obtain ⟨v, hv⟩ := hn
  have hd := (hr.word h v hv).1.mpr hw
  unfold EnvT.findH
  rw [hd]

/-- A name node with a nonzero name word: its number, its record, its CREC at the word. -/
theorem findH_of_ne (hr : EnvRep st (EnvV.ofT E wk) img e) {h : Handle} (hn : IsN st h)
    (hw : nw img.us h ≠ 0) : ∃ k c, st.declOf h = k + 1 ∧ E.consts[k]? = some c ∧
      e.off[k]? = some (nw img.us h) ∧ E.findH st h = some c ∧ CRecOK e.ews e.et (nw img.us h) c := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨h0, hk⟩ := hr.word h v hv
  cases hd : st.declOf h with
  | zero => exact absurd (h0.mp hd) hw
  | succ k =>
    have ho := hk k hd
    have hl : e.off.length = E.consts.size := hr.off_len
    have hlt : k < E.consts.size := by
      have := (List.getElem?_eq_some_iff.mp ho).1
      omega
    have hc : E.consts[k]? = some E.consts[k] := by simp [hlt]
    refine ⟨k, E.consts[k], rfl, hc, ho, ?_, hr.crec k _ _ hc ho⟩
    unfold EnvT.findH
    rw [hd]
    exact hc

/-- **Declared iff the name word is nonzero** (a name node). -/
theorem declared_eq (hr : EnvRep st (EnvV.ofT E wk) img e) {h : Handle} (hn : IsN st h) :
    E.declared st h = (nw img.us h != 0) := by
  by_cases hw : nw img.us h = 0
  · simp [EnvT.declared, findH_of_zero hr hn hw, hw]
  · obtain ⟨k, c, -, -, -, hf, -⟩ := findH_of_ne hr hn hw
    simp [EnvT.declared, hf, hw]

/-- A nonzero name word is the start of a CREC below `et` (so the kind-byte load is inside ENV). -/
theorem nw_lt (hr : EnvRep st (EnvV.ofT E wk) img e) {h : Handle} (hn : IsN st h) (hw : nw img.us h ≠ 0) :
    nw img.us h + 6 ≤ e.et := by
  obtain ⟨k, c, -, -, -, -, hc⟩ := findH_of_ne hr hn hw
  exact hc.1

/-- **A declared name is a constructor iff its CREC's kind byte is `CK_CTOR`.** -/
theorem isCtorH_eq (hr : EnvRep st (EnvV.ofT E wk) img e) {h : Handle} (hn : IsN st h) (hw : nw img.us h ≠ 0) :
    isCtorH st E h = (kindOf e.ews (nw img.us h) == 5) := by
  obtain ⟨k, c, -, -, -, hf, hc⟩ := findH_of_ne hr hn hw
  rw [kindOf_crec hc]
  unfold isCtorH
  rw [hf]
  cases c <;> rfl

/-- A name whose word is zero is not a constructor. -/
theorem isCtorH_of_zero (hr : EnvRep st (EnvV.ofT E wk) img e) {h : Handle} (hn : IsN st h) (hw : nw img.us h = 0) :
    isCtorH st E h = false := by
  unfold isCtorH
  rw [findH_of_zero hr hn hw]

/-- The CREC of constant `i` (`i < |consts|`) starts at `startOf e i`, decodes to `consts[i]` and lies below `et`. -/
theorem crec_at (hr : EnvRep st (EnvV.ofT E wk) img e) {i : Nat} (hi : i < E.consts.size) :
    e.off[i]? = some (startOf e i) ∧ CRecOK e.ews e.et (startOf e i) E.consts[i] := by
  have hl : e.off.length = E.consts.size := hr.off_len
  have hi' : i < e.off.length := by omega
  have ho : e.off[i]? = some e.off[i] := by simp [hi']
  have hs : startOf e i = e.off[i] := by simp [startOf, ho]
  rw [hs]
  exact ⟨ho, hr.crec i _ _ (by simp [EnvV.ofT, hi]) ho⟩

/-- TILE in `startOf` form. -/
theorem startOf_succ (hr : EnvRep st (EnvV.ofT E wk) img e) {i : Nat} (hi : i < E.consts.size) :
    startOf e i + crecSize e.ews (startOf e i) = startOf e (i + 1) := by
  exact hr.tile i _ (crec_at hr hi).1

theorem startOf_size (hr : EnvRep st (EnvV.ofT E wk) img e) : startOf e E.consts.size = e.et := by
  have hl : e.off.length = E.consts.size := hr.off_len
  unfold startOf
  rw [List.getElem?_eq_none (by omega)]
  rfl

/-- Every CREC starts below `et` (so the walk's end test tells the last one). -/
theorem startOf_lt (hr : EnvRep st (EnvV.ofT E wk) img e) {i : Nat} (hi : i < E.consts.size) :
    startOf e i + 6 ≤ e.et := by
  exact (crec_at hr hi).2.1

/-- Where the walk can be: at a CREC or at `et`. -/
theorem startOf_le (hr : EnvRep st (EnvV.ofT E wk) img e) {i : Nat} (hi : i ≤ E.consts.size) :
    startOf e i ≤ e.et := by
  rcases Nat.lt_or_eq_of_le hi with h | h
  · have := startOf_lt hr h
    omega
  · subst h
    rw [startOf_size hr]
    exact Nat.le_refl _

/-- The table test at a CREC whose kind byte is not `CK_IND` passes. -/
theorem tabOk_of_ne (hr : EnvRep st (EnvV.ofT E wk) img e) {i : Nat} (hi : i < E.consts.size)
    (hk : kindOf e.ews (startOf e i) ≠ 4) : tabOk st E wk e i = true := by
  have ho := (crec_at hr hi).1
  simp [tabOk, tableOfK, EnvV.ofT, ho, hk, hi]

/-- The table test at an IND CREC with c5 = 0 passes. -/
theorem tabOk_of_c5 (hr : EnvRep st (EnvV.ofT E wk) img e) {i : Nat} (hi : i < E.consts.size)
    (h5 : c5Of e.ews (startOf e i) = 0) : tabOk st E wk e i = true := by
  have ho := (crec_at hr hi).1
  simp [tabOk, tableOfK, EnvV.ofT, ho, h5, hi]

/-- The table test at an IND CREC with c5 = p ≠ 0: its constructor (the low half of word `p`) is a name node,
`p` lies below `et`, and the test is that the constructor's name word is nonzero. -/
theorem tabOk_of_tab (hr : EnvRep st (EnvV.ofT E wk) img e) (hd : (E.decode st).isSome) {i : Nat}
    (hi : i < E.consts.size) (hk : kindOf e.ews (startOf e i) = 4) (h5 : c5Of e.ews (startOf e i) ≠ 0) :
    c5Of e.ews (startOf e i) < e.et ∧ IsN st (fld (e.ews.getD (c5Of e.ews (startOf e i)) 0) 0 32) ∧
      tabOk st E wk e i = (nw img.us (fld (e.ews.getD (c5Of e.ews (startOf e i)) 0) 0 32) != 0) := by
  have ho := (crec_at hr hi).1
  have htk : tableOfK (EnvV.ofT E wk) e.ews e.off i =
      some (tableAt e.ews (c5Of e.ews (startOf e i)) E.consts[i]) := by
    simp [tableOfK, EnvV.ofT, ho, hk, h5, hi]
  have ht : E.tables.toList =
      (List.range E.consts.size).filterMap (tableOfK (EnvV.ofT E wk) e.ews e.off) := hr.tables
  have hmem : tableAt e.ews (c5Of e.ews (startOf e i)) E.consts[i] ∈ E.tables.toList := by
    rw [ht]
    exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, htk⟩
  obtain ⟨-, ⟨ts, hts⟩⟩ := decode_parts hd
  obtain ⟨p, hp⟩ := mapM_some_of_mem hts _ hmem
  obtain ⟨N, hN⟩ := ctor_of_decPT hp
  have hisN : IsN st (fld (e.ews.getD (c5Of e.ews (startOf e i)) 0) 0 32) := isN_of_decodeN hN
  refine ⟨?_, hisN, ?_⟩
  · have := hr.tables_in i E.consts[i] (startOf e i) (by simp [EnvV.ofT, hi]) ho hk h5
    unfold tableWords at this
    omega
  · simp only [tabOk, htk]
    exact declared_eq hr hisN

theorem rec_at (hr : EnvRep st (EnvV.ofT E wk) img e) (hd : (E.decode st).isSome) {i : Nat}
    (hi : i < E.consts.size) (hk : kindOf e.ews (startOf e i) = 6) :
    ∃ v mI rP isK rules, E.consts[i] = .recInfo v mI rP isK rules ∧
      fld (e.ews.getD (startOf e i + 4) 0) 0 32 = rules.length ∧
      ∀ j (hj : j < rules.length),
        fld (e.ews.getD (startOf e i + 4) 0) 32 32 + 2 * j + 2 ≤ e.et ∧
        fld (e.ews.getD (fld (e.ews.getD (startOf e i + 4) 0) 32 32 + 2 * j) 0) 0 32 = rules[j].ctor ∧
        IsN st rules[j].ctor := by
  obtain ⟨-, hcr⟩ := crec_at hr hi
  have hk' := kindOf_crec hcr
  rw [hk] at hk'
  obtain ⟨⟨cs, hcs⟩, -⟩ := decode_parts hd
  obtain ⟨ci, hci⟩ := mapM_some_of_mem hcs _ (Array.getElem_mem_toList hi)
  generalize E.consts[i] = c at hcr hk' hci ⊢
  cases c with
  | recInfo v mI rP isK rules =>
    obtain ⟨-, -, -, -, hK⟩ := hcr
    simp only [KindAt] at hK
    obtain ⟨-, -, -, -, hlen, hrules⟩ := hK
    obtain ⟨rs, hrs⟩ := rules_of_decCI hci
    refine ⟨v, mI, rP, isK, rules, rfl, hlen, fun j hj => ?_⟩
    obtain ⟨h1, h2, -⟩ := hrules j hj
    obtain ⟨rr, hrr⟩ := mapM_some_of_mem hrs _ (List.getElem_mem hj)
    obtain ⟨N, hN⟩ := ctor_of_decRule hrr
    exact ⟨h1, h2, isN_of_decodeN hN⟩
  | _ => simp [ckind] at hk'

end Rep

end ConLecheX86.F2.Prove.Env.FactsOk
