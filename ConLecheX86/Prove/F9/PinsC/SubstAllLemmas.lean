import ConLecheX86.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.Prove.Walk.LiftGoFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC

/-! ## Reading the arena -/

theorem idx8 {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) : (r * 8#64).toNat / 8 = e := by
  rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

theorem node_of_ent {st : Store} {e : Handle} {ent : Entry} (h : st.nodes[e]? = some ent) :
    st.node? e = some ent.node := by
  simp [Store.node?, h]

theorem tagOf_lt (v : Node) : tagOf v < 256 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]

/-- The tag byte of a live node, zero-extended to 32 bits. -/
theorem tag_rd {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0#64)) = BitVec.ofNat 32 (tagOf v) := by
  have ht : fld (ws.getD h 0#64) 0 8 = tagOf v := by
    obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
    exact (har.node h ent hent).1.tag
  unfold fld at ht
  apply BitVec.eq_of_toNat_eq
  have := tagOf_lt v
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← ht]
  simp

theorem tag_ne' {v : Node} {c : Nat} (h : (BitVec.ofNat 32 (tagOf v) == BitVec.ofNat 32 c) = false) :
    tagOf v ≠ c := by
  intro he; rw [he] at h; simp at h

theorem tag_eq' {v : Node} {c : Nat} (h : BitVec.ofNat 32 (tagOf v) = BitVec.ofNat 32 c) (hc : c < 256) :
    tagOf v = c := by
  have := congrArg BitVec.toNat h
  have h1 := tagOf_lt v
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem zext32_toNat {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = e := by
  simp only [BitVec.toNat_setWidth]; omega

/-- A node with a compound tag is a compound expression node. -/
theorem isComp_of_tag {st : Store} {e : Handle} {v : Node} (hv : st.node? e = some v)
    (h : tagOf v = 5 ∨ tagOf v = 6 ∨ tagOf v = 7 ∨ tagOf v = 8 ∨ tagOf v = 11) : IsComp st e := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h <;>
    exact ⟨_, ConLecheX86.Link.viewE_of_node hv, trivial⟩

/-- A handle in the arena is below `2^32`. -/
theorem lt32_of_ent {st : Store} {h : Nat} {ent : Entry} (hwf : st.WF) (he : st.nodes[h]? = some ent) :
    h < 2 ^ 32 := by
  have h1 : h + ent.node.words ≤ st.top := (hwf.span h ent he).2
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  have h4 := Node.words_pos ent.node
  omega

/-! ## The two ways out -/

theorem any2 {A B R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ (B ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

variable [XHost]

omit [XHost] in
theorem viewE_of_node' {st : Store} {e : Handle} {v : NodeE} (hv : st.node? e = some (.e v)) :
    st.viewE? e = some v := by
  unfold Store.viewE?; rw [hv]

omit [XHost] in
theorem viewLs_of_node {st : Store} {e : Handle} {l : List Handle} (hv : st.node? e = some (.ls l)) :
    st.viewLs? e = some l := by
  unfold Store.viewLs?; rw [hv]

omit [XHost] in
/-- A constant node's children: the name below it, the level list below it and a level-list node. -/
theorem const_facts {st : Store} (hwf : st.WF) {e c us : Nat} (hv : st.node? e = some (.e (.const c us))) :
    c < e ∧ us < e ∧ ∃ l, st.node? us = some (.ls l) := by
  have hd := decodeE_isSome_of_view hwf (viewE_of_node' hv)
  rw [Store.decodeE.eq_def, viewE_of_node hv] at hd
  simp only at hd
  cases h1 : below e c (st.decodeN c) with
  | none => rw [h1] at hd; simp [opt2] at hd
  | some N =>
    cases h2 : below e us (st.decodeLs us) with
    | none => rw [h1, h2] at hd; simp [opt2] at hd
    | some L =>
      have hc := (below_of_isSome (by rw [h1]; rfl : (below e c (st.decodeN c)).isSome)).1
      obtain ⟨hu, hu'⟩ := below_of_isSome (by rw [h2]; rfl : (below e us (st.decodeLs us)).isSome)
      rw [hu'] at h2
      obtain ⟨l, hl, -, -⟩ := decodeLs_inv h2
      exact ⟨hc, hu, l, node?_of_viewLs hl⟩

omit [XHost] in
/-- An application node's children: below it, and expressions. -/
theorem app_facts {st : Store} (hwf : st.WF) {e f a : Nat} (hv : st.node? e = some (.e (.app f a))) :
    f < e ∧ a < e ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
  have hd := decodeE_isSome_of_view hwf (viewE_of_node' hv)
  rw [Store.decodeE.eq_def, viewE_of_node hv] at hd
  simp only at hd
  by_cases hf : f < e
  · by_cases ha : a < e
    · rw [dif_pos hf, dif_pos ha] at hd
      cases h1 : st.decodeE f with
      | none => rw [h1] at hd; simp [opt2] at hd
      | some F =>
        cases h2 : st.decodeE a with
        | none => rw [h1, h2] at hd; simp [opt2] at hd
        | some A => exact ⟨hf, ha, rfl, rfl⟩
    · rw [dif_pos hf, dif_neg ha] at hd; simp at hd
  · rw [dif_neg hf] at hd; simp at hd

omit [XHost] in
theorem idx8_8 {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) :
    (r * 8#64 + 8#64).toNat / 8 = e + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr]; simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem pack_toNat' {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (pack a b).toNat = a + b * 2 ^ 32 := by
  unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega

omit [XHost] in
theorem lo32_pack {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 32 (pack a b) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, pack_toNat' ha hb, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem hi32_pack64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack a b >>> 32)) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, pack_toNat' ha hb,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem sw32_of {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hr, BitVec.toNat_ofNat]

omit [XHost] in
theorem ofNat32_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem ofNat32_ne {a b : Nat} (h : (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = false) : a ≠ b := by
  intro he; rw [he] at h; simp at h

omit [XHost] in
theorem isNil_of {st : Store} {us : Nat} {l : List Handle} (hl : st.node? us = some (.ls l)) :
    NatPins.isNilLs st us = l.isEmpty := by
  unfold NatPins.isNilLs
  rw [viewLs_of_node hl]
  cases l <;> rfl

omit [XHost] in
/-- The count word of a level-list node, and its length below `2^32`. -/
theorem ls_count {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {us : Nat}
    {l : List Handle} (hl : st.node? us = some (.ls l)) :
    ws.getD (us + 1) 0#64 = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hl
  have hf := (har.node _ ent hent).2
  have hfit := hwf.fits _ ent hent
  rw [he] at hf hfit
  exact ⟨hf.1, by simpa [Node.fits] using hfit⟩

omit [XHost] in
theorem ofNat64_toNat {u : Nat} (hu : u < 2 ^ 32) : (BitVec.ofNat 64 u).toNat = u := by
  rw [BitVec.toNat_ofNat]; omega

/-! ## The frame of the application case: five words and the return cell below the entry `rsp` -/

omit [XHost] in
theorem below8 {lo T : BitVec 64} (h : lo.toNat + 8 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion lo ((T - 8#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e : (T - 8#64).toNat = T.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) h, e]

omit [XHost] in
theorem sub_sub8 {T : BitVec 64} {a b : Nat} (hab : a + 8 = b) (_hb : b < 2 ^ 64) (_h : b ≤ T.toNat) :
    T - BitVec.ofNat 64 a - 8#64 = T - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem toNat_subk {T : BitVec 64} {a : Nat} (h : a ≤ T.toNat) : (T - BitVec.ofNat 64 a).toNat = T.toNat - a := by
  have hT := T.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem frame6 {lo T : BitVec 64} (h : lo.toNat + 48 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗ memRegion (T - 48#64) 8 ∗
      memRegion lo ((T - 48#64).toNat - lo.toNat) := by
  rw [below8 (by omega), below8 (T := T - 8#64) (by rw [toNat_subk (a := 8) (by omega)]; omega),
    sub_sub8 (a := 8) (b := 16) rfl (by decide) (by omega),
    below8 (T := T - 16#64) (by rw [toNat_subk (a := 16) (by omega)]; omega),
    sub_sub8 (a := 16) (b := 24) rfl (by decide) (by omega),
    below8 (T := T - 24#64) (by rw [toNat_subk (a := 24) (by omega)]; omega),
    sub_sub8 (a := 24) (b := 32) rfl (by decide) (by omega),
    below8 (T := T - 32#64) (by rw [toNat_subk (a := 32) (by omega)]; omega),
    sub_sub8 (a := 32) (b := 40) rfl (by decide) (by omega),
    below8 (T := T - 40#64) (by rw [toNat_subk (a := 40) (by omega)]; omega),
    sub_sub8 (a := 40) (b := 48) rfl (by decide) (by omega)]

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

omit [XHost] in
theorem sub_40_8 {T : BitVec 64} (h : 48 ≤ T.toNat) : T - 40#64 - 8 = T - 48#64 := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  show (2 ^ 64 - 8 + ((2 ^ 64 - 40 % 2 ^ 64 + T.toNat) % 2 ^ 64)) % 2 ^ 64 = _
  omega

omit [XHost] in
theorem lo_pack_toNat {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (pack f a))).toNat = f := by
  rw [lo32_pack hf ha, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem hi_pack_toNat {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (pack f a >>> 32))).toNat = a := by
  rw [hi32_pack64 hf ha, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem any_first {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem nodes_of_dec {st : Store} {h : Nat} (hd : (st.decodeE h).isSome) : ∃ ent, st.nodes[h]? = some ent := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, he, -⟩ := node?_eq_some hv
  exact ⟨ent, he⟩

omit [XHost] in
/-- The frame given back: five words and the return cell, the area below. -/
theorem join6 {lo T v1 v2 v3 v4 v5 : BitVec 64} (h : lo.toNat + 48 ≤ T.toNat) :
    ((T - 8#64) ↦₆₄ v1) ∗ ((T - 16#64) ↦₆₄ v2) ∗ ((T - 24#64) ↦₆₄ v3) ∗ ((T - 32#64) ↦₆₄ v4) ∗
      ((T - 40#64) ↦₆₄ v5) ∗ memRegion (T - 48#64) 8 ∗ memRegion lo ((T - 48#64).toNat - lo.toNat) ⊢
    memRegion lo (T.toNat - lo.toNat) := by
  rw [frame6 h]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))

omit [XHost] in
/-- The node's tag outside the six the entry tests: `e` itself, the store unchanged. -/
theorem scaM_leaf {n r : Handle} {st : Store} {e : Handle} {v : Node} (hv : st.node? e = some v)
    (h4 : tagOf v ≠ 4) (h5 : tagOf v ≠ 5) (h6 : tagOf v ≠ 6) (h7 : tagOf v ≠ 7) (h8 : tagOf v ≠ 8)
    (h11 : tagOf v ≠ 11) : scaM n r st e = some (e, st) := by
  show scaM' n r st e = some (e, st)
  cases hw : st.viewE? e with
  | none => exact scaM_none hw
  | some w =>
    have hv' := node?_of_viewE hw
    rw [hv] at hv'
    cases hv'
    rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [tagOf] at h4 h5 h6 h7 h8 h11
    · exact scaM_bvar hw
    · exact scaM_fvar hw
    · exact scaM_sort hw
    · exact scaM_natLit hw
    · exact scaM_strLit hw

omit [XHost] in
theorem scaM_const' {n r : Handle} {st : Store} {e c us : Handle} (hv : st.node? e = some (.e (.const c us))) :
    scaM n r st e = some (if c == n && NatPins.isNilLs st us then r else e, st) :=
  scaM_const (ConLecheX86.Link.viewE_of_node hv)

omit [XHost] in
theorem wKey_def (ws : List (BitVec 64)) (j : Nat) : wKey ws j = ws.getD (2 * j) 0#64 := rfl
omit [XHost] in
theorem wGen_def (ws : List (BitVec 64)) (j : Nat) : wGen ws j = (ws.getD (2 * j + 1) 0#64).setWidth 32 := rfl
omit [XHost] in
theorem wRes_def (ws : List (BitVec 64)) (j : Nat) :
    wRes ws j = ((ws.getD (2 * j + 1) 0#64) >>> 32).setWidth 32 := rfl
omit [XHost] in
theorem kslot15 (i : Nat) : kslot kSall i = 983040 + i := by
  show 15 * 65536 + i = 983040 + i; omega

/-- The area words outside slot `j`. -/
def SlotRest (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) : SepProp :=
  (a ↦₆₄* ws.take (2 * j)) ∗ ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2))

omit [XHost] in
theorem lo32_eq (v : BitVec 64) : v.setWidth 32 = v.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

omit [XHost] in
theorem hi32_eq (v : BitVec 64) : (v >>> 32).setWidth 32 = v.extractLsb' 32 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

omit [XHost] in
theorem drop_getD {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

omit [XHost] in
/-- **The slot `j` of the area at the address `A`** (`A = a + 16 j`): the key, the stamp, the result, the rest. -/
theorem slot_cells (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = ((A ↦₆₄ wKey ws j) ∗ (((A + 8#64) ↦₃₂ wGen ws j) ∗
      (((A + 12#64) ↦₃₂ wRes ws j) ∗ SlotRest a ws j))) := by
  subst hA
  rw [words_cell a ws (2 * j) (by omega), show 8 * (2 * j) = 16 * j by omega, drop_getD (by omega),
    pointsToWords64_cons,
    pointsTo64_halves (a + BitVec.ofNat 64 (16 * j) + 8#64), wKey_def, wGen_def, wRes_def, lo32_eq, hi32_eq]
  have e12 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 4#64 = a + BitVec.ofNat 64 (16 * j) + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 8#64 = a + BitVec.ofNat 64 (16 * j) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e12, e16, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
  show _ = _ ∗ (_ ∗ (_ ∗ ((a ↦₆₄* ws.take (2 * j)) ∗
    ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2)))))
  rw [sepConj_assoc, sepConj_left_comm (a ↦₆₄* ws.take (2 * j)), sepConj_left_comm (a ↦₆₄* ws.take (2 * j))]

omit [XHost] in
/-- The text's slot address (`((key * HC) >> 44) & -16`, the area's base, kind 15's offset) is the area's byte
`16 * kslot 15 (slotOf key)`. -/
theorem slot_addr15 (wbase key : BitVec 64) :
    wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + 15728640#64 =
      wbase + BitVec.ofNat 64 (16 * kslot kSall (slotOf key)) := by
  have hs := ConLecheX86.Prove.Walk.slotOf_lt key
  have hs' : slotOf key < 65536 := hs
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [ConLecheX86.Prove.Walk.LiftGo.and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show _ = 16 * ((key * 11400714819323198485#64).toNat / 2 ^ 48)
    rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  rw [kslot15]
  apply BitVec.eq_of_toNat_eq
  have hw' := wbase.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem toNat_setWidth32 (r : BitVec 32) : (BitVec.setWidth 64 r).toNat = r.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (by decide))

omit [XHost] in
/-- A memo hit gives the walk's value (the store unchanged). -/
theorem scaM_of_hit {n r : Nat} {st : Store} {key : BitVec 64} {res : BitVec 32} {e : Nat} (hk : key.toNat = e)
    (h : ScaP n r st key res) : scaM n r st e = some (res.toNat, st) := by
  obtain ⟨-, m', hgo⟩ := h
  unfold scaM; rw [← hk, hgo]; rfl

theorem pre_eq (T : Tables) (N : Nat) (x : QArgs T SC0Args) (t : MachineData) :
    (scaB T N).pre x t = (QCells x.x ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) := rfl

/-- A give-up of `subst_const_all`. -/
theorem sc_give {T : Tables} {N : Nat} {x : QArgs T SC0Args} {R : SepProp} {ra a : Int64} {t st : MachineData}
    (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hk : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) : (scaB T N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hk⟩, hm⟩

/-- **A return of `subst_const_all`** with the ghost state `x'`. -/
theorem sc_ret {T : Tables} {N : Nat} {x : QArgs T SC0Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (x' : QX T) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hms : MakeStep x.x x') (hq' : QRep x')
    (hacc' : T.acc x'.S x'.tv) (hgen : x'.gen = x.x.gen) (hmo : MemoOK (ScaP x.a.n x.a.r x'.st) kSall x'.gen x'.ws)
    (hmod : scaM x.a.n x.a.r x.x.st x.a.e = some (st.regs.rax.toBitVec.toNat, x'.st))
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((QCells x' ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R)) :
    (scaB T N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  show _ ⊢ ∃∗ x'' : QX T, ⌜MakeStep x.x x'' ∧ QRep x'' ∧ T.acc x''.S x''.tv ∧ x''.gen = x.x.gen ∧
      MemoOK (ScaP x.a.n x.a.r x''.st) kSall x''.gen x''.ws ∧
      scaM x.a.n x.a.r x.x.st x.a.e = some (st.regs.rax.toBitVec.toNat, x''.st)⌝ ∗
    (QCells x'' ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat))
  refine entails_trans ?_ (sepExists_intro x')
  rw [emp_sepConj]
  exact pure_intro ⟨hms, hq', hacc', hgen, hmo, hmod⟩

end ConLecheX86.Prove.F9.PinsC.SCA
