import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.F2.Store.Store2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.EnvFacts

/-- **Every element of a successful `mapM` succeeds.** -/
theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ a ∈ l, (f a).isSome = true := by
  intro l
  induction l with
  | nil => intro r _ a ha; cases ha
  | cons b t ih =>
    intro r h a ha
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, -⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [hy]; rfl
    · exact ih hys a ha'

/-- A NAME handle that decodes is a node. -/
theorem node_of_decodeN {st : Store} {u : Handle} (h : (st.decodeN u).isSome = true) :
    (st.node? u).isSome = true := by
  cases hv : st.node? u with
  | none =>
    have h0 : st.viewN? u = none := by unfold Store.viewN?; rw [hv]
    have hd : st.decodeN u = none := by rw [Store.decodeN.eq_def, h0]
    rw [hd] at h; cases h
  | some v => rfl

/-- A LEVEL handle that decodes is a node. -/
theorem node_of_decodeL {st : Store} {u : Handle} (h : (st.decodeL u).isSome = true) :
    (st.node? u).isSome = true := by
  cases hv : st.node? u with
  | none =>
    have h0 : st.viewL? u = none := by unfold Store.viewL?; rw [hv]
    have hd : st.decodeL u = none := by rw [Store.decodeL.eq_def, h0]
    rw [hd] at h; cases h
  | some v => rfl

/-- An EXPRESSION handle that decodes is a node. -/
theorem node_of_decodeE {st : Store} {u : Handle} (h : (st.decodeE u).isSome = true) :
    (st.node? u).isSome = true := by
  cases hv : st.node? u with
  | none =>
    have h0 : st.viewE? u = none := by unfold Store.viewE?; rw [hv]
    have hd : st.decodeE u = none := by rw [Store.decodeE.eq_def, h0]
    rw [hd] at h; cases h
  | some v => rfl

/-- The handles of a constant VALUE that decodes (its name, its type and its level parameters). -/
theorem live_of_decCV {st : Store} {cv : CValH} (hs : (st.decCV cv).isSome = true) :
    ∀ u ∈ CValH.hs cv, (st.node? u).isSome = true := by
  obtain ⟨y, h⟩ := Option.isSome_iff_exists.mp hs
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, d, hd, -⟩ := h
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu1
  · exact node_of_decodeN (by rw [ha]; rfl)
  · rcases List.mem_cons.mp hu1 with rfl | hu2
    · exact node_of_decodeE (by rw [hd]; rfl)
    · exact node_of_decodeN (mapM_isSome (hb : cv.lps.mapM st.decodeN = some b) u hu2)

/-- The handles of a rule's FIRE data that decode (its levels and its pins). -/
theorem live_of_decFire {st : Store} {f : RecRuleFireH} (hs : (st.decFire f).isSome = true) :
    ∀ u ∈ RecRuleFireH.hs f, (st.node? u).isSome = true := by
  obtain ⟨y, h⟩ := Option.isSome_iff_exists.mp hs
  cases f with
  | plain => intro u hu; cases hu
  | nested lv ps =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    intro u hu
    rcases List.mem_append.mp hu with hl | hp
    · exact node_of_decodeL (mapM_isSome (ha : lv.mapM st.decodeL = some a) u hl)
    · exact node_of_decodeE (mapM_isSome (hb : ps.mapM st.decodeE = some b) u hp)
  | levels lv =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, -⟩ := h
    intro u hu
    exact node_of_decodeL (mapM_isSome (ha : lv.mapM st.decodeL = some a) u hu)

/-- The handles of a recursor RULE that decodes (its constructor, its right-hand side, its fire data). -/
theorem live_of_decRule {st : Store} {rl : RecRuleH} (hs : (st.decRule rl).isSome = true) :
    ∀ u ∈ RecRuleH.hs rl, (st.node? u).isSome = true := by
  obtain ⟨y, h⟩ := Option.isSome_iff_exists.mp hs
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨n, hn, f, hf, r, hr, -⟩ := h
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu1
  · exact node_of_decodeN (by rw [hn]; rfl)
  · rcases List.mem_cons.mp hu1 with rfl | hu2
    · exact node_of_decodeE (by rw [hr]; rfl)
    · exact live_of_decFire (by rw [hf]; rfl) u hu2

/-- **THE RECORD: every handle of a constant record that decodes is a node of the store.** The six arms are
the six of `CInfoH.hs`: a DEFN's value and a REC's right-hand sides are the
two that `FoundLives`' `ConstLive` does not reach, and they are here. -/
theorem live_of_decCI {st : Store} {c : CInfoH} (hs : (st.decCI c).isSome = true) :
    ∀ u ∈ CInfoH.hs c, (st.node? u).isSome = true := by
  obtain ⟨ci, h⟩ := Option.isSome_iff_exists.mp hs
  cases c with
  | axiomInfo v =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, -⟩ := h
    exact live_of_decCV (by rw [ha]; rfl)
  | thmInfo v =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, -⟩ := h
    exact live_of_decCV (by rw [ha]; rfl)
  | defnInfo v x hint =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu1
    · exact node_of_decodeE (by rw [hb]; rfl)
    · exact live_of_decCV (by rw [ha]; rfl) u hu1
  | ctorInfo v nP nF T =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu1
    · exact node_of_decodeN (by rw [hb]; rfl)
    · exact live_of_decCV (by rw [ha]; rfl) u hu1
  | indInfo v caps =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    simp only [Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨p, hp, q, hq, -⟩ := hb
    intro u hu
    rcases List.mem_append.mp hu with hv | hc
    · exact live_of_decCV (by rw [ha]; rfl) u hv
    · rcases List.mem_append.mp hc with hall | hct
      · exact node_of_decodeN (mapM_isSome (hp : caps.all.mapM st.decodeN = some p) u hall)
      · exact node_of_decodeN (mapM_isSome (hq : caps.ctors.mapM st.decodeN = some q) u hct)
  | recInfo v mI rP isK rs =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    intro u hu
    rcases List.mem_append.mp hu with hv | hr
    · exact live_of_decCV (by rw [ha]; rfl) u hv
    · obtain ⟨rl, hrl, hu'⟩ := List.mem_flatMap.mp hr
      exact live_of_decRule (mapM_isSome hb rl hrl) u hu'

/-- **THE TABLE: every handle of a projection table that decodes is a node of the store.** -/
theorem live_of_decPT {st : Store} {t : ProjTableH} (hs : (st.decPT t).isSome = true) :
    ∀ u ∈ ProjTableH.hs t, (st.node? u).isSome = true := by
  obtain ⟨pt, h⟩ := Option.isSome_iff_exists.mp hs
  simp only [Store.decPT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨n, hn, l, hl, c, hc, b, hb, -⟩ := h
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu1
  · exact node_of_decodeN (by rw [hn]; rfl)
  · rcases List.mem_cons.mp hu1 with rfl | hu2
    · exact node_of_decodeN (by rw [hc]; rfl)
    · rcases List.mem_append.mp hu2 with hlp | hbd
      · exact node_of_decodeN (mapM_isSome (hl : t.levelParams.mapM st.decodeN = some l) u hlp)
      · exact node_of_decodeE (mapM_isSome (hb : t.bodies.toList.mapM st.decodeE = some b) u hbd)

/-- A handle whose node exists lies below the store's top (`WF.span` with `Node.words_pos`, read through
`WF2.toWF`). -/
theorem lt_top_of_node {st : Store} (hwf : st.WF2) {u : Handle} (h : (st.node? u).isSome = true) :
    u < st.top := by
  unfold Store.node? at h
  cases hent : st.nodes[u]? with
  | none => rw [hent] at h; cases h
  | some ent => exact lt_top_of_nodes hwf.toWF hent

/-! ## The two premises -/

/-- **`EnvAtBoundary.live`, unconditionally**: from the table's decode, every handle of every record is a node
of the store and lies below its top. The `x.sb ≤ h` guard of the premise is not needed. -/
theorem live_of_decode {st : Store} {E : EnvT} (hwf : st.WF2) (hd : (E.decode st).isSome = true)
    {k : Nat} {c : CInfoH} (hc : E.consts[k]? = some c) :
    ∀ u ∈ CInfoH.hs c, u < st.top ∧ (st.node? u).isSome = true := by
  have hmem : c ∈ E.consts.toList := by
    obtain ⟨hk, hgk⟩ := Array.getElem?_eq_some_iff.mp hc
    exact hgk ▸ Array.getElem_mem_toList hk
  have hci : (st.decCI c).isSome = true := by
    unfold EnvT.decode at hd
    cases ha : E.consts.toList.mapM st.decCI with
    | none => simp [ha] at hd
    | some a => exact mapM_isSome ha c hmem
  intro u hu
  have hn := live_of_decCI hci u hu
  exact ⟨lt_top_of_node hwf hn, hn⟩

/-- **`EnvAtBoundary.tables_live`, unconditionally**: the same for the projection tables. -/
theorem tables_live_of_decode {st : Store} {E : EnvT} (hwf : st.WF2)
    (hd : (E.decode st).isSome = true) {j : Nat} {tb : ProjTableH} (ht : E.tables[j]? = some tb) :
    ∀ u ∈ ProjTableH.hs tb, u < st.top ∧ (st.node? u).isSome = true := by
  have hmem : tb ∈ E.tables.toList := by
    obtain ⟨hj, hgj⟩ := Array.getElem?_eq_some_iff.mp ht
    exact hgj ▸ Array.getElem_mem_toList hj
  have hpt : (st.decPT tb).isSome = true := by
    unfold EnvT.decode at hd
    cases ha : E.consts.toList.mapM st.decCI with
    | none => simp [ha] at hd
    | some a =>
      cases hb : E.tables.toList.mapM st.decPT with
      | none => simp [ha, hb] at hd
      | some b => exact mapM_isSome hb tb hmem
  intro u hu
  have hn := live_of_decPT hpt u hu
  exact ⟨lt_top_of_node hwf hn, hn⟩

end ConLecheX86.F2.Prove.Cap16.EnvFacts
