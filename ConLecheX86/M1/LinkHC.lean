module

public import ConLecheX86.M1.LinkBase

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## Helpers: under `WF`, `node?` and the views are injective -/

/-- Under `WF`, two handles holding the same node are equal (the index is the inverse of the node
map). -/
theorem node?_inj {st : Store} (hwf : st.WF) {a b : Handle} {v : Node}
    (ha : st.node? a = some v) (hb : st.node? b = some v) : a = b := by
  have h1 := (hwf.index v a).mpr ha
  have h2 := (hwf.index v b).mpr hb
  rw [h1] at h2
  exact Option.some.inj h2

theorem viewE_inj {st : Store} (hwf : st.WF) {a b : Handle} {x : NodeE}
    (ha : st.viewE? a = some x) (hb : st.viewE? b = some x) : a = b :=
  node?_inj hwf (node?_of_viewE ha) (node?_of_viewE hb)

theorem viewL_inj {st : Store} (hwf : st.WF) {a b : Handle} {x : NodeL}
    (ha : st.viewL? a = some x) (hb : st.viewL? b = some x) : a = b :=
  node?_inj hwf (node?_of_viewL ha) (node?_of_viewL hb)

theorem viewLs_inj {st : Store} (hwf : st.WF) {a b : Handle} {x : List Handle}
    (ha : st.viewLs? a = some x) (hb : st.viewLs? b = some x) : a = b :=
  node?_inj hwf (node?_of_viewLs ha) (node?_of_viewLs hb)

theorem viewN_inj {st : Store} (hwf : st.WF) {a b : Handle} {x : NodeN}
    (ha : st.viewN? a = some x) (hb : st.viewN? b = some x) : a = b :=
  node?_inj hwf (node?_of_viewN ha) (node?_of_viewN hb)

theorem viewS_inj {st : Store} (hwf : st.WF) {a b : Handle} {x : String}
    (ha : st.viewS? a = some x) (hb : st.viewS? b = some x) : a = b :=
  node?_inj hwf (node?_of_viewS ha) (node?_of_viewS hb)

theorem decodeS_inj {st : Store} (hwf : st.WF) {a b : Handle} {x : String}
    (ha : st.decodeS a = some x) (hb : st.decodeS b = some x) : a = b := by
  unfold Store.decodeS at ha hb
  exact viewS_inj hwf ha hb

/-- Equal bytes, equal handles: a string's node and the node of a byte array of the same bytes are one. -/
theorem decodeB_inj {st : Store} (hwf : st.WF) {a b : Handle} {x : ByteArray}
    (ha : st.decodeB a = some x) (hb : st.decodeB b = some x) : a = b :=
  node?_inj hwf (node?_of_viewB hwf ha) (node?_of_viewB hwf hb)

theorem decodeN_inj {st : Store} (hwf : st.WF) {a b : Handle} {n : Name}
    (ha : st.decodeN a = some n) (hb : st.decodeN b = some n) : a = b := by
  induction n generalizing a b with
  | anonymous =>
    exact viewN_inj hwf (decodeN_inv ha) (decodeN_inv hb)
  | str p x ih =>
    obtain ⟨pa, xa, va, -, -, dpa, dxa⟩ := decodeN_inv ha
    obtain ⟨pb, xb, vb, -, -, dpb, dxb⟩ := decodeN_inv hb
    have hp : pa = pb := ih dpa dpb
    have hx : xa = xb := decodeS_inj hwf dxa dxb
    subst hp hx
    exact viewN_inj hwf va vb
  | num p k ih =>
    obtain ⟨pa, va, -, dpa⟩ := decodeN_inv ha
    obtain ⟨pb, vb, -, dpb⟩ := decodeN_inv hb
    have hp : pa = pb := ih dpa dpb
    subst hp
    exact viewN_inj hwf va vb

theorem decodeL_inj {st : Store} (hwf : st.WF) {a b : Handle} {u : Level}
    (ha : st.decodeL a = some u) (hb : st.decodeL b = some u) : a = b := by
  induction u generalizing a b with
  | zero =>
    exact viewL_inj hwf (decodeL_inv ha) (decodeL_inv hb)
  | succ u ih =>
    obtain ⟨ca, va, -, dca⟩ := decodeL_inv ha
    obtain ⟨cb, vb, -, dcb⟩ := decodeL_inv hb
    have hc : ca = cb := ih dca dcb
    subst hc
    exact viewL_inj hwf va vb
  | max u v ihu ihv =>
    obtain ⟨ua, wa, va, -, -, dua, dwa⟩ := decodeL_inv ha
    obtain ⟨ub, wb, vb, -, -, dub, dwb⟩ := decodeL_inv hb
    have hu : ua = ub := ihu dua dub
    have hw : wa = wb := ihv dwa dwb
    subst hu hw
    exact viewL_inj hwf va vb
  | imax u v ihu ihv =>
    obtain ⟨ua, wa, va, -, -, dua, dwa⟩ := decodeL_inv ha
    obtain ⟨ub, wb, vb, -, -, dub, dwb⟩ := decodeL_inv hb
    have hu : ua = ub := ihu dua dub
    have hw : wa = wb := ihv dwa dwb
    subst hu hw
    exact viewL_inj hwf va vb
  | param n =>
    obtain ⟨na, va, -, dna⟩ := decodeL_inv ha
    obtain ⟨nb, vb, -, dnb⟩ := decodeL_inv hb
    have hn : na = nb := decodeN_inj hwf dna dnb
    subst hn
    exact viewL_inj hwf va vb

/-- Pointwise injectivity of the list decode (from `decodeL_inj`). -/
theorem decodeLList_inj {st : Store} (hwf : st.WF) {hs₁ hs₂ : List Handle} {us : List Level}
    (h₁ : st.decodeLList hs₁ = some us) (h₂ : st.decodeLList hs₂ = some us) : hs₁ = hs₂ := by
  induction hs₁ generalizing hs₂ us with
  | nil =>
    cases hs₂ with
    | nil => rfl
    | cons u t =>
      simp only [Store.decodeLList, Option.some.injEq] at h₁
      subst h₁
      simp only [Store.decodeLList] at h₂
      obtain ⟨_, _, _, _, hc⟩ := (opt2_eq_some.1 h₂)
      exact absurd hc (List.cons_ne_nil _ _)
  | cons u₁ t₁ ih =>
    cases hs₂ with
    | nil =>
      simp only [Store.decodeLList, Option.some.injEq] at h₂
      subst h₂
      simp only [Store.decodeLList] at h₁
      obtain ⟨_, _, _, _, hc⟩ := (opt2_eq_some.1 h₁)
      exact absurd hc (List.cons_ne_nil _ _)
    | cons u₂ t₂ =>
      simp only [Store.decodeLList] at h₁ h₂
      obtain ⟨l₁, r₁, dl₁, dr₁, hc₁⟩ := (opt2_eq_some.1 h₁)
      obtain ⟨l₂, r₂, dl₂, dr₂, hc₂⟩ := (opt2_eq_some.1 h₂)
      rw [← hc₂] at hc₁
      obtain ⟨hl, hr⟩ := List.cons.inj hc₁
      subst hl hr
      have hu : u₁ = u₂ := decodeL_inj hwf dl₁ dl₂
      have ht : t₁ = t₂ := ih dr₁ dr₂
      rw [hu, ht]

theorem decodeLs_inj {st : Store} (hwf : st.WF) {a b : Handle} {us : List Level}
    (ha : st.decodeLs a = some us) (hb : st.decodeLs b = some us) : a = b := by
  obtain ⟨hsa, va, -, da⟩ := decodeLs_inv ha
  obtain ⟨hsb, vb, -, db⟩ := decodeLs_inv hb
  have hs : hsa = hsb := decodeLList_inj hwf da db
  subst hs
  exact viewLs_inj hwf va vb

/-- A node's handle is not 0. -/
theorem viewE_pos {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : 0 < h := by
  unfold Store.viewE? at hv
  split at hv
  · rename_i hn
    unfold Store.node? at hn
    obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
    exact (hwf.span h ent he).1
  · cases hv

theorem decodeE_inj {st : Store} (hwf : st.WF) {a b : Handle} {e : Expr}
    (ha : st.decodeE a = some e) (hb : st.decodeE b = some e) : a = b := by
  induction e generalizing a b with
  | bvar i =>
    exact viewE_inj hwf (decodeE_bvar_inv ha) (decodeE_bvar_inv hb)
  | fvar idx ty ih =>
    obtain ⟨ia, ta, ea, va, -, dta⟩ := decodeE_fvar_inv ha
    obtain ⟨ib, tb, eb, vb, -, dtb⟩ := decodeE_fvar_inv hb
    have ht : ta = tb := ih dta dtb
    subst ht
    rcases numIn_inj (viewE_pos hwf va) (viewE_pos hwf vb) (ea.symm.trans eb) with ⟨-, rfl⟩ | ⟨-, -, h⟩
    · exact viewE_inj hwf va vb
    · exact h
  | sort u =>
    obtain ⟨ua, va, -, dua⟩ := decodeE_sort_inv ha
    obtain ⟨ub, vb, -, dub⟩ := decodeE_sort_inv hb
    have hu : ua = ub := decodeL_inj hwf dua dub
    subst hu
    exact viewE_inj hwf va vb
  | const n us =>
    obtain ⟨na, ua, va, -, -, dna, dua⟩ := decodeE_const_inv ha
    obtain ⟨nb, ub, vb, -, -, dnb, dub⟩ := decodeE_const_inv hb
    have hn : na = nb := decodeN_inj hwf dna dnb
    have hu : ua = ub := decodeLs_inj hwf dua dub
    subst hn hu
    exact viewE_inj hwf va vb
  | app f x ihf ihx =>
    obtain ⟨fa, xa, va, -, -, dfa, dxa⟩ := decodeE_app_inv ha
    obtain ⟨fb, xb, vb, -, -, dfb, dxb⟩ := decodeE_app_inv hb
    have hf : fa = fb := ihf dfa dfb
    have hx : xa = xb := ihx dxa dxb
    subst hf hx
    exact viewE_inj hwf va vb
  | lam ty body iht ihb =>
    obtain ⟨ta, ba, va, -, -, dta, dba⟩ := decodeE_lam_inv ha
    obtain ⟨tb, bb, vb, -, -, dtb, dbb⟩ := decodeE_lam_inv hb
    have ht : ta = tb := iht dta dtb
    have hb' : ba = bb := ihb dba dbb
    subst ht hb'
    exact viewE_inj hwf va vb
  | forallE ty body iht ihb =>
    obtain ⟨ta, ba, va, -, -, dta, dba⟩ := decodeE_forallE_inv ha
    obtain ⟨tb, bb, vb, -, -, dtb, dbb⟩ := decodeE_forallE_inv hb
    have ht : ta = tb := iht dta dtb
    have hb' : ba = bb := ihb dba dbb
    subst ht hb'
    exact viewE_inj hwf va vb
  | letE ty val body iht ihv ihb =>
    obtain ⟨ta, wa, ba, va, -, -, -, dta, dwa, dba⟩ := decodeE_letE_inv ha
    obtain ⟨tb, wb, bb, vb, -, -, -, dtb, dwb, dbb⟩ := decodeE_letE_inv hb
    have ht : ta = tb := iht dta dtb
    have hw : wa = wb := ihv dwa dwb
    have hb' : ba = bb := ihb dba dbb
    subst ht hw hb'
    exact viewE_inj hwf va vb
  | lit l =>
    cases l with
    | natVal v =>
      exact viewE_inj hwf (decodeE_natLit_inv ha) (decodeE_natLit_inv hb)
    | strVal x =>
      obtain ⟨sa, va, -, dsa⟩ := decodeE_strLit_inv ha
      obtain ⟨sb, vb, -, dsb⟩ := decodeE_strLit_inv hb
      have hs : sa = sb := decodeS_inj hwf dsa dsb
      subst hs
      exact viewE_inj hwf va vb
    | byteArrayVal x =>
      obtain ⟨wa, va, ma, -, da⟩ := decodeE_byteLit_inv ha
      obtain ⟨wb, vb, mb, -, db⟩ := decodeE_byteLit_inv hb
      have hs := decodeB_inj hwf da db
      rw [litKid_of_le ma, litKid_of_le mb] at hs
      have hw : wa = wb := by rw [← Nat.sub_add_cancel ma, hs, Nat.sub_add_cancel mb]
      subst hw
      exact viewE_inj hwf va vb
  | proj sn i x ih =>
    obtain ⟨na, xa, va, -, -, dna, dxa⟩ := decodeE_proj_inv ha
    obtain ⟨nb, xb, vb, -, -, dnb, dxb⟩ := decodeE_proj_inv hb
    have hn : na = nb := decodeN_inj hwf dna dnb
    have hx : xa = xb := ih dxa dxb
    subst hn hx
    exact viewE_inj hwf va vb

theorem beq_decodeE {st : Store} (hwf : st.WF) {a b : Handle} {ea eb : Expr}
    (ha : st.decodeE a = some ea) (hb : st.decodeE b = some eb) : (ea == eb) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl
    exact decodeE_inj hwf ha hb
  · rintro rfl
    rw [ha] at hb
    exact Option.some.inj hb

theorem beq_decodeL {st : Store} (hwf : st.WF) {a b : Handle} {ua ub : Level}
    (ha : st.decodeL a = some ua) (hb : st.decodeL b = some ub) : (ua == ub) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl
    exact decodeL_inj hwf ha hb
  · rintro rfl
    rw [ha] at hb
    exact Option.some.inj hb

theorem beq_decodeN {st : Store} (hwf : st.WF) {a b : Handle} {na nb : Name}
    (ha : st.decodeN a = some na) (hb : st.decodeN b = some nb) : (na == nb) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl
    exact decodeN_inj hwf ha hb
  · rintro rfl
    rw [ha] at hb
    exact Option.some.inj hb

end ConLecheX86.Link
