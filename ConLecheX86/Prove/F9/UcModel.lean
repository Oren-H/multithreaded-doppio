import ConLecheX86.Prove.F9.UcSpec
import ConLecheX86.Prove.F9.LpModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Lp

namespace ConLecheX86.Prove.F9.Uc

/-! ## 1. The memo-free answer -/

/-- **The memo-free answer of `uc_go`** at mode `md`: the leaf answers of `stepU` and the `andA` of the
children in the text's order, with no visited set (`nslGo` / `nsGo` with the set taken out, the mode test of
`proj` first, as the text runs it). -/
def ucAns (st : Store) (md : Nat) (h : Handle) : Option Bool :=
  match st.viewE? h with
  | some (.bvar _) => some true
  | some (.sort _) => some true
  | some (.natLit _) => some true
  | some (.strLit w) => some (litAns md w)
  | some (.const n _) => some (n != md)
  | some (.fvar _ ty) => if _hty : ty < h then ucAns st md ty else none
  | some (.app f a) =>
    if _hf : f < h then if _ha : a < h then andA (ucAns st md f) (ucAns st md a) else none else none
  | some (.lam ty b) =>
    if _hty : ty < h then if _hb : b < h then andA (ucAns st md ty) (ucAns st md b) else none else none
  | some (.forallE ty b) =>
    if _hty : ty < h then if _hb : b < h then andA (ucAns st md ty) (ucAns st md b) else none else none
  | some (.letE ty v b) =>
    if _hty : ty < h then if _hv : v < h then if _hb : b < h then
      andA (ucAns st md ty) (andA (ucAns st md v) (ucAns st md b))
    else none else none else none
  | some (.proj sn _ e) =>
    if sn = md then some false else if _he : e < h then ucAns st md e else none
  | none => none
termination_by h

variable {st : Store} {md : Nat}

/-! ## 2. The raw unfoldings (a view hypothesis and the `<` facts only, no `WF`) -/

section raw
variable {h : Handle}

theorem ucAns_bvar {i : Nat} (hv : st.viewE? h = some (.bvar i)) : ucAns st md h = some true := by
  rw [ucAns]; simp [hv]

theorem ucAns_sort {u : Nat} (hv : st.viewE? h = some (.sort u)) : ucAns st md h = some true := by
  rw [ucAns]; simp [hv]

theorem ucAns_natLit {n : Nat} (hv : st.viewE? h = some (.natLit n)) : ucAns st md h = some true := by
  rw [ucAns]; simp [hv]

theorem ucAns_strLit {x : Nat} (hv : st.viewE? h = some (.strLit x)) :
    ucAns st md h = some (litAns md x) := by
  rw [ucAns]; simp [hv]

theorem ucAns_const {n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    ucAns st md h = some (n != md) := by
  rw [ucAns]; simp [hv]

theorem ucAns_fvar {i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) (hty : ty < h) :
    ucAns st md h = ucAns st md ty := by
  rw [ucAns]; simp [hv, hty]

theorem ucAns_app {f a : Nat} (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h) :
    ucAns st md h = andA (ucAns st md f) (ucAns st md a) := by
  rw [ucAns]; simp [hv, hf, ha]

theorem ucAns_lam {t b : Nat} (hv : st.viewE? h = some (.lam t b)) (ht : t < h) (hb : b < h) :
    ucAns st md h = andA (ucAns st md t) (ucAns st md b) := by
  rw [ucAns]; simp [hv, ht, hb]

theorem ucAns_forallE {t b : Nat} (hv : st.viewE? h = some (.forallE t b)) (ht : t < h) (hb : b < h) :
    ucAns st md h = andA (ucAns st md t) (ucAns st md b) := by
  rw [ucAns]; simp [hv, ht, hb]

theorem ucAns_letE {t v b : Nat} (hv : st.viewE? h = some (.letE t v b)) (ht : t < h) (hv' : v < h)
    (hb : b < h) : ucAns st md h = andA (ucAns st md t) (andA (ucAns st md v) (ucAns st md b)) := by
  rw [ucAns]; simp [hv, ht, hv', hb]

/-- A `proj` whose structure NAME is the mode: the text answers `false` without reading the subject. -/
theorem ucAns_proj_hit {sn i e : Nat} (hv : st.viewE? h = some (.proj sn i e)) (hsn : sn = md) :
    ucAns st md h = some false := by
  rw [ucAns]; simp [hv, hsn]

theorem ucAns_proj {sn i e : Nat} (hv : st.viewE? h = some (.proj sn i e)) (hsn : ¬ sn = md)
    (he : e < h) : ucAns st md h = ucAns st md e := by
  rw [ucAns]; simp [hv, hsn, he]

/-- Off the expression nodes the answer is undefined (`stepU`'s catch-all). -/
theorem ucAns_none (hv : st.viewE? h = none) : ucAns st md h = none := by
  rw [ucAns]; simp [hv]

end raw

/-! ## 3. A name handle is never `0` (the two places where the text tests the mode) -/

/-- **A constant's NAME handle is never `0`**: it decodes as a NAME node, and every live handle is at least
`1` (`Store.WF.span`). This is what makes the text's `n != md` agree with `nslGo`'s `true` at `md = 0`. -/
theorem const_name_ne_zero (hwf : st.WF) {h n us : Handle}
    (hv : st.node? h = some (.e (.const n us))) : n ≠ 0 := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  obtain ⟨h1, -⟩ := opt2_isSome hd
  by_cases hn : n < h
  · have h1' : (st.decodeN n).isSome = true := by simpa [below, hn] using h1
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 h1'
    obtain ⟨vn, -, hnode⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeN hnm
    exact Nat.one_le_iff_ne_zero.mp (handle_bounds hwf hnode).1
  · simp [below, hn] at h1

/-- **A projection's structure-NAME handle is never `0`**: the same way. This is what makes the text's
`sn = md` test harmless at `md = 0`, where `nslGo` has no such test. -/
theorem proj_name_ne_zero (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hv : st.node? h = some (.e (.proj sn i e))) : sn ≠ 0 := by
  have hd : (st.decodeE h).isSome = true := decodes_of_node hwf hv
  rw [Store.decodeE, viewE_of_node hv] at hd
  by_cases he : e < h
  · simp only [he, dite_true] at hd
    obtain ⟨h1, -⟩ := opt2_isSome hd
    by_cases hn : sn < h
    · have h1' : (st.decodeN sn).isSome = true := by simpa [below, hn] using h1
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 h1'
      obtain ⟨vn, -, hnode⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeN hnm
      exact Nat.one_le_iff_ne_zero.mp (handle_bounds hwf hnode).1
    · simp [below, hn] at h1
  · simp [he] at hd

/-! ## 4. The one-level equations -/

/-- One level at an expression node. -/
theorem ucAns_step (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) :
    ucAns st md h = stepU md (ucAns st md) (.e v) := by
  have hve := viewE_of_node hv
  cases v with
  | bvar i => rw [ucAns_bvar hve]; rfl
  | sort u => rw [ucAns_sort hve]; rfl
  | natLit n => rw [ucAns_natLit hve]; rfl
  | strLit x => rw [ucAns_strLit hve]; rfl
  | const n us => rw [ucAns_const hve]; rfl
  | fvar i ty => rw [ucAns_fvar hve (kidE_fvar hwf hv).1]; rfl
  | app f a =>
    obtain ⟨h1, h2, -, -⟩ := kidE_app hwf hv
    rw [ucAns_app hve h1 h2]; rfl
  | lam t b =>
    obtain ⟨h1, h2, -, -⟩ := kidE_lam hwf hv
    rw [ucAns_lam hve h1 h2]; rfl
  | forallE t b =>
    obtain ⟨h1, h2, -, -⟩ := kidE_forallE hwf hv
    rw [ucAns_forallE hve h1 h2]; rfl
  | letE t x b =>
    obtain ⟨h1, h2, h3, -, -, -⟩ := kidE_letE hwf hv
    rw [ucAns_letE hve h1 h2 h3]; rfl
  | proj sn i e =>
    by_cases hsn : sn = md
    · rw [ucAns_proj_hit hve hsn]
      simp only [stepU, hsn, ite_true]
    · rw [ucAns_proj hve hsn (kidE_proj hwf hv).1]
      simp only [stepU, hsn, ite_false]

/-- **The one-level equations of the walk hold for `ucAns`** : at every live node, the leaf
answer or the `andA` of the children's answers in the text's order. -/
theorem ucAns_spec (hwf : st.WF) : UcSpec st md (ucAns st md) := by
  intro h v hv
  cases v with
  | e x => exact ucAns_step hwf hv
  | l x => rw [ucAns_none (by simp [Store.viewE?, hv])]; rfl
  | ls us => rw [ucAns_none (by simp [Store.viewE?, hv])]; rfl
  | n x => rw [ucAns_none (by simp [Store.viewE?, hv])]; rfl
  | s x => rw [ucAns_none (by simp [Store.viewE?, hv])]; rfl
  | bs x => rw [ucAns_none (by simp [Store.viewE?, hv])]; rfl

/-! ## 5. The memo policy: a sound visited set -/

/-- A visited set is SOUND when every handle in it answers `true` (the walks mark only `true` nodes). -/
def SoundU (st : Store) (md : Nat) (vis : HSet) : Prop :=
  ∀ x, vis.contains x = true → ucAns st md x = some true

theorem SoundU.empty : SoundU st md {} := by
  intro x hx
  simp at hx

theorem SoundU.insert {vis : HSet} {x : Handle} (hs : SoundU st md vis)
    (hx : ucAns st md x = some true) : SoundU st md (vis.insert x) := by
  intro y hy
  simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact hs y hy

/-! ## 6. The string-literal walk (`md = 0`) -/

theorem nslGo_memo_aux (hwf : st.WF) : ∀ (h : Nat) (vis : HSet), (∃ e, st.viewE? h = some e) →
    SoundU st 0 vis →
    ∃ b vis', nslGo st h vis = some (b, vis') ∧ ucAns st 0 h = some b ∧ SoundU st 0 vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis ⟨l, hl⟩ hs
  by_cases hc : vis.contains h = true
  · exact ⟨true, vis, by rw [nslGo]; simp [hc], hs h hc, hs⟩
  rw [nslGo]
  simp only [hc, Bool.false_eq_true, ite_false, hl]
  have hnode := node_of_viewE hl
  cases l with
  | bvar i => exact ⟨true, vis, rfl, ucAns_bvar hl, hs⟩
  | sort u => exact ⟨true, vis, rfl, ucAns_sort hl, hs⟩
  | natLit n => exact ⟨true, vis, rfl, ucAns_natLit hl, hs⟩
  | strLit x =>
    by_cases hm : x < byteMark
    · exact ⟨false, vis, by simp [hm], by rw [ucAns_strLit hl]; simp [litAns, hm], hs⟩
    · exact ⟨true, vis, by simp [hm], by rw [ucAns_strLit hl]; simp [litAns, hm], hs⟩
  | const n us =>
    refine ⟨true, vis, rfl, ?_, hs⟩
    rw [ucAns_const hl]
    simp [const_name_ne_zero hwf hnode]
  | fvar i ty =>
    obtain ⟨h1, h2⟩ := kidE_fvar hwf hnode
    have heq := ucAns_fvar (md := 0) hl h1
    simp only [h1, dite_true]
    rw [heq]
    exact chain_last (ih ty h1 vis h2 hs) fun ht v hv => hv.insert (by rw [heq, ht])
  | proj sn i e =>
    obtain ⟨h1, h2⟩ := kidE_proj hwf hnode
    have heq := ucAns_proj (md := 0) hl (proj_name_ne_zero hwf hnode) h1
    simp only [h1, dite_true]
    rw [heq]
    exact chain_last (ih e h1 vis h2 hs) fun ht v hv => hv.insert (by rw [heq, ht])
  | app f a =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_app hwf hnode
    have heq := ucAns_app (md := 0) hl h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih f h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih a h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [heq, ht1, ht2]; rfl)
  | lam t b =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_lam hwf hnode
    have heq := ucAns_lam (md := 0) hl h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih b h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [heq, ht1, ht2]; rfl)
  | forallE t b =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_forallE hwf hnode
    have heq := ucAns_forallE (md := 0) hl h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih b h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [heq, ht1, ht2]; rfl)
  | letE t x b =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kidE_letE hwf hnode
    have heq := ucAns_letE (md := 0) hl h1 h2 h3
    simp only [h1, h2, h3, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h4 hs) fun ht1 v1 hs1 =>
      chain (ih x h2 v1 h5 hs1) fun ht2 v2 hs2 =>
        chain_last (ih b h3 v2 h6 hs2) fun ht3 v3 hs3 =>
          hs3.insert (by rw [heq, ht1, ht2, ht3]; rfl)

/-- **THE MEMO LEMMA, the string-literal walk**: `nslGo` with a sound visited set answers `ucAns st 0`, and
leaves a sound set. -/
theorem nslGo_memo (hwf : st.WF) {h : Handle} {vis : HSet} (hv : ∃ e, st.viewE? h = some e)
    (hs : SoundU st 0 vis) :
    ∃ b vis', nslGo st h vis = some (b, vis') ∧ ucAns st 0 h = some b ∧ SoundU st 0 vis' :=
  nslGo_memo_aux hwf h vis hv hs

/-- **THE LINK, string literals**: the model's `hasStrLitH` is the negation of the machine's answer in mode
`0`. -/
theorem hasStrLitH_eq (hwf : st.WF) {h : Handle} (hv : ∃ e, st.viewE? h = some e) :
    hasStrLitH st h = (ucAns st 0 h).map (!·) := by
  obtain ⟨b, vis', hr, ha, -⟩ := nslGo_memo hwf hv SoundU.empty
  simp [hasStrLitH, hr, ha]

/-! ## 7. The mention walk (`md = s ≠ 0`) -/

theorem nsGo_memo_aux (hwf : st.WF) (hmd : md ≠ 0) : ∀ (h : Nat) (vis : HSet),
    (∃ e, st.viewE? h = some e) → SoundU st md vis →
    ∃ b vis', nsGo st md h vis = some (b, vis') ∧ ucAns st md h = some b ∧ SoundU st md vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis ⟨l, hl⟩ hs
  by_cases hc : vis.contains h = true
  · exact ⟨true, vis, by rw [nsGo]; simp [hc], hs h hc, hs⟩
  rw [nsGo]
  simp only [hc, Bool.false_eq_true, ite_false, hl]
  have hnode := node_of_viewE hl
  cases l with
  | bvar i => exact ⟨true, vis, rfl, ucAns_bvar hl, hs⟩
  | sort u => exact ⟨true, vis, rfl, ucAns_sort hl, hs⟩
  | natLit n => exact ⟨true, vis, rfl, ucAns_natLit hl, hs⟩
  | strLit x =>
    refine ⟨true, vis, rfl, ?_, hs⟩
    rw [ucAns_strLit hl]
    simp [litAns, hmd]
  | const n us => exact ⟨n != md, vis, rfl, ucAns_const hl, hs⟩
  | fvar i ty =>
    obtain ⟨h1, h2⟩ := kidE_fvar hwf hnode
    have heq := ucAns_fvar (md := md) hl h1
    simp only [h1, dite_true]
    rw [heq]
    exact chain_last (ih ty h1 vis h2 hs) fun ht v hv => hv.insert (by rw [heq, ht])
  | proj sn i e =>
    by_cases hsn : sn = md
    · refine ⟨false, vis, ?_, ucAns_proj_hit hl hsn, hs⟩
      simp [hsn]
    · obtain ⟨h1, h2⟩ := kidE_proj hwf hnode
      have heq := ucAns_proj (md := md) hl hsn h1
      simp only [hsn, beq_iff_eq, ite_false, h1, dite_true]
      rw [heq]
      exact chain_last (ih e h1 vis h2 hs) fun ht v hv => hv.insert (by rw [heq, ht])
  | app f a =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_app hwf hnode
    have heq := ucAns_app (md := md) hl h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih f h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih a h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [heq, ht1, ht2]; rfl)
  | lam t b =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_lam hwf hnode
    have heq := ucAns_lam (md := md) hl h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih b h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [heq, ht1, ht2]; rfl)
  | forallE t b =>
    obtain ⟨h1, h2, h3, h4⟩ := kidE_forallE hwf hnode
    have heq := ucAns_forallE (md := md) hl h1 h2
    simp only [h1, h2, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h3 hs) fun ht1 v1 hs1 =>
      chain_last (ih b h2 v1 h4 hs1) fun ht2 v2 hs2 =>
        hs2.insert (by rw [heq, ht1, ht2]; rfl)
  | letE t x b =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kidE_letE hwf hnode
    have heq := ucAns_letE (md := md) hl h1 h2 h3
    simp only [h1, h2, h3, dite_true]
    rw [heq]
    exact chain (ih t h1 vis h4 hs) fun ht1 v1 hs1 =>
      chain (ih x h2 v1 h5 hs1) fun ht2 v2 hs2 =>
        chain_last (ih b h3 v2 h6 hs2) fun ht3 v3 hs3 =>
          hs3.insert (by rw [heq, ht1, ht2, ht3]; rfl)

/-- **THE MEMO LEMMA, the mention walk**: `nsGo st md` with a sound visited set answers `ucAns st md`, and
leaves a sound set (`md` a real name handle). -/
theorem nsGo_memo (hwf : st.WF) (hmd : md ≠ 0) {h : Handle} {vis : HSet}
    (hv : ∃ e, st.viewE? h = some e) (hs : SoundU st md vis) :
    ∃ b vis', nsGo st md h vis = some (b, vis') ∧ ucAns st md h = some b ∧ SoundU st md vis' :=
  nsGo_memo_aux hwf hmd h vis hv hs

/-- **THE LINK, mentions**: the model's `mentionsSorryH` at a real name handle is the negation of the
machine's answer in that mode. -/
theorem mentionsSorryH_eq (hwf : st.WF) (hmd : md ≠ 0) {h : Handle} (hv : ∃ e, st.viewE? h = some e) :
    mentionsSorryH st md h = (ucAns st md h).map (!·) := by
  obtain ⟨b, vis', hr, ha, -⟩ := nsGo_memo hwf hmd hv SoundU.empty
  simp [mentionsSorryH, hr, ha]

/-! ## 8. The mode `0` of the mention walk (NOT what the machine computes there) -/

/-! ## 9. Totality -/

end ConLecheX86.Prove.F9.Uc
