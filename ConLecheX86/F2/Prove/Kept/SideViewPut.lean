import ConLecheX86.F2.Prove.Kept.SidePut
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.Prove.Kept.XView

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept.SideViewPut

open ConLecheX86.Prove.Kept.XGet

/-! ## The side table seen as an X-map (`SX`): the same probe -/

theorem key_lo (t : SideImg) (i : Nat) : t.key i = lo32 ((SX t).slot i) := by
  show (t.slots.getD i 0).toNat % 2 ^ 32 = (t.slots.getD i 0#64).toNat / 2 ^ 0 % 2 ^ 32
  rw [Nat.pow_zero, Nat.div_one]; rfl

theorem findAux_SX (t : SideImg) (h : Nat) : ∀ f d, t.findAux h f d = (SX t).findAux h f d
  | 0, _ => rfl
  | f + 1, d => by
    have ih := findAux_SX t h f (d + 1)
    have hk : t.key (t.walk (t.home h) d) = lo32 ((SX t).slot ((SX t).walk ((SX t).home h) d)) :=
      key_lo t _
    show (if t.slot (t.walk (t.home h) d) = 0 then none
        else if t.key (t.walk (t.home h) d) = h then some (t.walk (t.home h) d) else t.findAux h f (d + 1)) =
      (if (SX t).slot ((SX t).walk ((SX t).home h) d) = 0#64 then none
        else if lo32 ((SX t).slot ((SX t).walk ((SX t).home h) d)) = h then some ((SX t).walk ((SX t).home h) d)
        else (SX t).findAux h f (d + 1))
    rw [hk, ih]; rfl

theorem find_SX (t : SideImg) (h : Nat) : t.find h = (SX t).find h := by
  unfold SideImg.find XImg.find; rw [findAux_SX]; rfl

theorem get_SX (t : SideImg) (h : Nat) :
    t.get h = match (SX t).find h with | some i => t.val i | none => 0 := by
  unfold SideImg.get; rw [find_SX]; cases (SX t).find h <;> rfl

/-- The probe's stop in a side table (an empty slot always exists, `SideOK`). -/
theorem stop_path {t : SideImg} (hok : SideOK t) (h : Nat) : ∃ ds, ds < (SX t).n ∧
    (SX t).stop h = (SX t).walk ((SX t).home h) ds ∧
    ((SX t).slot ((SX t).stop h) = 0#64 ∨ lo32 ((SX t).slot ((SX t).stop h)) = h) ∧
    ∀ d', d' < ds → (SX t).slot ((SX t).walk ((SX t).home h) d') ≠ 0#64 ∧
      lo32 ((SX t).slot ((SX t).walk ((SX t).home h) d')) ≠ h := by
  obtain ⟨ds, -, h2, h3, h4, h5⟩ := XImg.stopAux_path (SX t) h (SX t).n 0
  obtain ⟨de, hde, hze⟩ := SP.exists_empty hok ((SX t).home h)
  have hds : ds ≤ de := by
    apply Nat.le_of_not_lt; intro hlt
    exact (h5 de (Nat.zero_le _) hlt).1 hze
  have hst : (SX t).stop h = (SX t).walk ((SX t).home h) ds := h3
  refine ⟨ds, by omega, hst, ?_, fun d' hd' => h5 d' (Nat.zero_le _) hd'⟩
  rw [hst]; exact h4 (by omega)

/-! ## Counting: every occupied slot holds a key of the model's memo -/

theorem smallAt_node {st : Store} {h : Handle} (hs : st.smallAt h = true) :
    ∃ v, st.node? h = some v ∧ v.small = true := by
  unfold Store.smallAt at hs
  cases hn : st.node? h with
  | none => rw [hn] at hs; cases hs
  | some v => rw [hn] at hs; exact ⟨v, rfl, hs⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hl, hinj => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hl.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy))⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have := hinj b (List.mem_cons_of_mem _ hb) a (by simp) hfb
    exact hl.1 (this ▸ hb)

/-- A key of the model's memo that is a 12-byte node is found by the probe. -/
theorem found {st : Store} {tm : Memo Handle Handle} {t : SideImg}
    (hv : SideView st (fun k => tm.get? k) t) {k : Handle} (hs : st.smallAt k = true)
    (hk : (tm.get? k).isSome = true) : ∃ j, (SX t).find k = some j := by
  obtain ⟨v, hn, hsm⟩ := smallAt_node hs
  rcases hv.get k v hn hsm with ⟨-, hm⟩ | ⟨x, hx, hx0, -⟩
  · have hm' : tm.get? k = none := hm
    rw [hm'] at hk; cases hk
  · cases hf : (SX t).find k with
    | none =>
      have : t.get k = 0 := by rw [get_SX, hf]
      omega
    | some j => exact ⟨j, rfl⟩

/-- **Every occupied slot holds a 12-byte key of the model's memo, and the probe of that key finds it**: the
memo's 12-byte keys are found (`found`) at different slots, and there are as many as occupied slots
(`count = occ`, `count = smallCount`). -/
theorem occ_found {st : Store} {tm : Memo Handle Handle} {t : SideImg}
    (hv : SideView st (fun k => tm.get? k) t) (hc : t.count = tm.smallCount st)
    {i : Nat} (hi : i < t.n) (hsi : t.slot i ≠ 0#64) :
    (tm.get? (t.key i)).isSome = true ∧ st.smallAt (t.key i) = true ∧ (SX t).find (t.key i) = some i := by
  refine Classical.byContradiction (fun hno => ?_)
  have hK : ∀ k, k ∈ (tm.map.filter (fun k _ => st.smallAt k)).keys →
      (tm.get? k).isSome = true ∧ st.smallAt k = true := by
    intro k hk
    rw [Std.HashMap.mem_keys, Std.HashMap.mem_filter] at hk
    obtain ⟨hm, hf⟩ := hk
    rw [Std.HashMap.getKey_eq] at hf
    exact ⟨Std.HashMap.mem_iff_isSome_getElem?.mp hm, hf⟩
  have hg : ∀ k, k ∈ (tm.map.filter (fun k _ => st.smallAt k)).keys →
      (SX t).find k = some (((SX t).find k).getD 0) := by
    intro k hk
    obtain ⟨j, hj⟩ := found hv (hK k hk).2 (hK k hk).1
    rw [hj]; rfl
  have hO : ((List.range t.n).filter (fun i => t.slot i != 0#64)).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  have hL : (((tm.map.filter (fun k _ => st.smallAt k)).keys).map (fun k => ((SX t).find k).getD 0)).Nodup := by
    refine nodup_map_of_inj Std.HashMap.nodup_keys (fun a ha b hb hab => ?_)
    have h1 := (XImg.find_spec (hg a ha)).2.2
    have h2 := (XImg.find_spec (hg b hb)).2.2
    rw [hab] at h1
    exact h1.symm.trans h2
  have hsub : ((tm.map.filter (fun k _ => st.smallAt k)).keys).map (fun k => ((SX t).find k).getD 0) ⊆
      ((List.range t.n).filter (fun i => t.slot i != 0#64)).erase i := by
    intro j hj
    obtain ⟨k, hk, hkj⟩ := List.mem_map.mp hj
    have hf := hg k hk
    rw [hkj] at hf
    obtain ⟨hjn, hjs, hjl⟩ := XImg.find_spec hf
    rw [hO.mem_erase_iff]
    have hjs' : t.slot j ≠ 0#64 := hjs
    refine ⟨?_, List.mem_filter.mpr ⟨List.mem_range.mpr hjn, by simpa using hjs'⟩⟩
    intro hji
    apply hno
    have hki : t.key i = k := by rw [key_lo, ← hji]; exact hjl
    rw [hki]
    exact ⟨(hK k hk).1, (hK k hk).2, hji ▸ hf⟩
  have hlen := hL.length_le_of_subset hsub
  rw [List.length_map, List.length_erase_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hsi⟩),
    Std.HashMap.length_keys] at hlen
  have e1 : (tm.map.filter (fun k _ => st.smallAt k)).size = tm.smallCount st := rfl
  have e2 : ((List.range t.n).filter (fun i => t.slot i != 0#64)).length = t.occ := rfl
  have e3 := hv.ok.count
  have hpos : 0 < ((List.range t.n).filter (fun i => t.slot i != 0#64)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hsi⟩)
  omega

/-! ## A put at the stop slot: the probes after -/

/-- **The probes after a write at `h`'s stop slot** `j` (empty, or holding `h`) of a word `w ≠ 0` of key `h`:
the probe of `h` finds `j`; every other key's probe answers as before (a found key's chain does not pass an empty
slot, and a key that is not found is in no slot: `hD`). -/
theorem fill_find {X X' : XImg} (hlg : X'.lg = X.lg) {h j : Nat} {w : BitVec 64}
    (hsl : ∀ i, X'.slot i = if i = j then w else X.slot i)
    (hstop : X.stop h = j) (hor : X.slot j = 0#64 ∨ lo32 (X.slot j) = h)
    (hpath : ∀ k, ∃ ds, ds < X.n ∧ X.stop k = X.walk (X.home k) ds ∧
      ∀ d', d' < ds → X.slot (X.walk (X.home k) d') ≠ 0#64 ∧ lo32 (X.slot (X.walk (X.home k) d')) ≠ k)
    (hw0 : w ≠ 0#64) (hwl : lo32 w = h)
    (hD : ∀ i, i < X.n → X.slot i ≠ 0#64 → X.find (lo32 (X.slot i)) = some i) :
    X'.find h = some j ∧ ∀ k, k ≠ h → X'.find k = X.find k := by
  have hn : X'.n = X.n := XImg.n_congr hlg
  have hhome : ∀ x, X'.home x = X.home x := XImg.home_congr hlg
  have hwalk : ∀ x d, X'.walk x d = X.walk x d := XImg.walk_congr hlg
  have hreach : ∀ k ds, ds < X.n → X'.slot (X.walk (X.home k) ds) ≠ 0#64 →
      lo32 (X'.slot (X.walk (X.home k) ds)) = k →
      (∀ d', d' < ds → X'.slot (X.walk (X.home k) d') ≠ 0#64 ∧ lo32 (X'.slot (X.walk (X.home k) d')) ≠ k) →
      X'.find k = some (X.walk (X.home k) ds) := by
    intro k ds hds hz hl hpre
    have hz' : X'.slot (X'.walk (X'.home k) ds) ≠ 0#64 := by rw [hwalk, hhome]; exact hz
    have hl' : lo32 (X'.slot (X'.walk (X'.home k) ds)) = k := by rw [hwalk, hhome]; exact hl
    have hpre' : ∀ d', d' < ds → X'.slot (X'.walk (X'.home k) d') ≠ 0#64 ∧
        lo32 (X'.slot (X'.walk (X'.home k) d')) ≠ k := by
      intro d' hd'; rw [hwalk, hhome]; exact hpre d' hd'
    unfold XImg.find
    have := XImg.findAux_reach X' hz' hl' hpre' ds (X'.n - ds - 1) 0 (by omega)
    rw [show X'.n - ds - 1 + ds + 1 = X'.n by omega] at this
    rw [this, hwalk, hhome]
  obtain ⟨ds, hds, hsw, hpre⟩ := hpath h
  rw [hstop] at hsw
  constructor
  ·
    rw [hsw]
    refine hreach h ds hds ?_ ?_ ?_
    · rw [← hsw, hsl, if_pos rfl]; exact hw0
    · rw [← hsw, hsl, if_pos rfl]; exact hwl
    · intro d' hd'
      have hne : X.walk (X.home h) d' ≠ j := by
        intro he; rw [hsw] at he
        have := XImg.walk_inj X (by omega) hds he
        omega
      rw [hsl, if_neg hne]; exact hpre d' hd'
  · intro k hk
    cases hf : X.find k with
    | some i =>
      obtain ⟨hin, his, hil⟩ := XImg.find_spec hf
      have hsi : X.stop k = i := XImg.stop_of_find hf
      obtain ⟨dk, hdk, hskw, hprek⟩ := hpath k
      rw [hsi] at hskw
      have hij : i ≠ j := by
        intro he
        rcases hor with hz | hl
        · rw [← he] at hz; exact his hz
        · rw [← he, hil] at hl; exact hk hl
      have hpre2 : ∀ d', d' < dk → X'.slot (X.walk (X.home k) d') ≠ 0#64 ∧
          lo32 (X'.slot (X.walk (X.home k) d')) ≠ k := by
        intro d' hd'
        rw [hsl]
        split
        · exact ⟨hw0, by rw [hwl]; exact fun he => hk he.symm⟩
        · exact hprek d' hd'
      rw [hskw]
      refine hreach k dk hdk ?_ ?_ hpre2
      · rw [← hskw, hsl, if_neg hij]; exact his
      · rw [← hskw, hsl, if_neg hij]; exact hil
    | none =>
      cases hf' : X'.find k with
      | none => rfl
      | some i =>
        exfalso
        obtain ⟨hin, his, hil⟩ := XImg.find_spec hf'
        rw [hn] at hin
        have hij : i ≠ j := by
          intro he; rw [he, hsl, if_pos rfl, hwl] at hil; exact hk hil.symm
        rw [hsl, if_neg hij] at his hil
        have := hD i hin his
        rw [hil, hf] at this
        cases this

/-! ## The word a put stores -/

theorem word_toNat {h v : Nat} (hh : h < 2 ^ 32) (hv32 : v < 2 ^ 32) :
    (sideWord h v).toNat = h + 2 ^ 32 * v := by
  unfold sideWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt (by omega)]

theorem word_ne {h v : Nat} (h0 : h ≠ 0) (hh : h < 2 ^ 32) (hv32 : v < 2 ^ 32) : sideWord h v ≠ 0#64 := by
  intro he
  have := congrArg BitVec.toNat he
  rw [word_toNat hh hv32, BitVec.toNat_zero] at this
  omega

theorem word_lo {h v : Nat} (hh : h < 2 ^ 32) (hv32 : v < 2 ^ 32) : lo32 (sideWord h v) = h := by
  show (sideWord h v).toNat / 2 ^ 0 % 2 ^ 32 = h
  rw [word_toNat hh hv32, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

theorem word_key {h v : Nat} (hh : h < 2 ^ 32) (hv32 : v < 2 ^ 32) : (sideWord h v).toNat % 2 ^ 32 = h := by
  rw [word_toNat hh hv32, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

theorem word_val {h v : Nat} (hh : h < 2 ^ 32) (hv32 : v < 2 ^ 32) : (sideWord h v).toNat / 2 ^ 32 = v := by
  rw [word_toNat hh hv32, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hh, Nat.zero_add]

/-! ## The side table after a write at the stop slot -/

theorem slot_set (t : SideImg) (j : Nat) (w : BitVec 64) (c : Nat) (i : Nat) (hj : j < t.slots.length) :
    ({ t with slots := t.slots.set j w, count := c } : SideImg).slot i = if i = j then w else t.slot i := by
  simp only [SideImg.slot]
  by_cases h : i = j
  · subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-- Filling an empty slot adds one occupied slot. -/
theorem occ_fill_new (t : SideImg) {j : Nat} {w : BitVec 64} (c : Nat) (hj : j < t.n) (hjl : j < t.slots.length)
    (hz : t.slot j = 0#64) (hw0 : w ≠ 0#64) :
    ({ t with slots := t.slots.set j w, count := c } : SideImg).occ = t.occ + 1 := by
  show ((List.range t.n).filter (fun i => ({ t with slots := t.slots.set j w, count := c } : SideImg).slot i != 0)).length =
    ((List.range t.n).filter (fun i => t.slot i != 0)).length + 1
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine countP_range_bump (fun i => t.slot i != 0)
    (fun i => ({ t with slots := t.slots.set j w, count := c } : SideImg).slot i != 0) (j := j) _ hj ?_ ?_ ?_
  · show (t.slot j != 0#64) = false
    rw [hz]; rfl
  · show (({ t with slots := t.slots.set j w, count := c } : SideImg).slot j != 0#64) = true
    rw [slot_set t j w c j hjl, if_pos rfl]; simpa using hw0
  · intro i hi
    show (({ t with slots := t.slots.set j w, count := c } : SideImg).slot i != 0#64) = (t.slot i != 0#64)
    rw [slot_set t j w c i hjl, if_neg hi]

/-- Overwriting an occupied slot with a word `≠ 0` keeps the occupied slots. -/
theorem occ_fill_hit (t : SideImg) {j : Nat} {w : BitVec 64} (c : Nat) (hjl : j < t.slots.length)
    (hz : t.slot j ≠ 0#64) (hw0 : w ≠ 0#64) :
    ({ t with slots := t.slots.set j w, count := c } : SideImg).occ = t.occ := by
  show ((List.range t.n).filter (fun i => ({ t with slots := t.slots.set j w, count := c } : SideImg).slot i != 0)).length =
    ((List.range t.n).filter (fun i => t.slot i != 0)).length
  congr 1
  apply List.filter_congr
  intro i _
  show (({ t with slots := t.slots.set j w, count := c } : SideImg).slot i != 0#64) = (t.slot i != 0#64)
  rw [slot_set t j w c i hjl]
  by_cases hij : i = j
  · rw [if_pos hij, hij]
    have e1 : (w != 0#64) = true := by simpa using hw0
    have e2 : (t.slot j != 0#64) = true := by simpa using hz
    rw [e1, e2]
  · rw [if_neg hij]

/-- **The view after a write of `h ↦ v` at `h`'s stop slot** (empty, or holding `h`), with the count `c` of the
image after: the model's memo after its put `tm.put h v`. -/
theorem view_fill {st : Store} {tm : Memo Handle Handle} {t : SideImg}
    (hv : SideView st (fun k => tm.get? k) t) (hc : t.count = tm.smallCount st)
    {h v : Nat} (hs : st.smallAt h = true) (h0 : h ≠ 0) (hh : h < 2 ^ 32) (hv0 : v ≠ 0) (hv32 : v < 2 ^ 32)
    (c : Nat) (hcocc : c = ({ t with slots := t.slots.set ((SX t).stop h) (sideWord h v), count := c } : SideImg).occ)
    (hcl : c ≤ t.limit)
    (hor : t.slot ((SX t).stop h) = 0#64 ∨ lo32 ((SX t).slot ((SX t).stop h)) = h) :
    SideView st (fun k => (tm.put h v).get? k)
      ({ t with slots := t.slots.set ((SX t).stop h) (sideWord h v), count := c } : SideImg) := by
  have hok := hv.ok
  obtain ⟨vh, hnh, hsmh⟩ := smallAt_node hs
  have hjn : (SX t).stop h < t.n := XImg.stop_lt (SX t) h
  generalize hj : (SX t).stop h = j at hor hcocc hjn ⊢
  have hjl : j < t.slots.length := by rw [hok.len]; exact hjn
  have hsl : ∀ i, ({ t with slots := t.slots.set j (sideWord h v), count := c } : SideImg).slot i =
      if i = j then sideWord h v else t.slot i := fun i => slot_set t j _ c i hjl
  have hkey : ∀ i, ({ t with slots := t.slots.set j (sideWord h v), count := c } : SideImg).key i =
      if i = j then h else t.key i := by
    intro i
    show (({ t with slots := t.slots.set j (sideWord h v), count := c } : SideImg).slot i).toNat % 2 ^ 32 = _
    rw [hsl]
    split
    · exact word_key hh hv32
    · rfl
  have hD : ∀ i, i < (SX t).n → (SX t).slot i ≠ 0#64 → (SX t).find (lo32 ((SX t).slot i)) = some i := by
    intro i hi hsi
    have := (occ_found hv hc hi hsi).2.2
    rw [key_lo] at this; exact this
  have hpath : ∀ k, ∃ ds, ds < (SX t).n ∧ (SX t).stop k = (SX t).walk ((SX t).home k) ds ∧
      ∀ d', d' < ds → (SX t).slot ((SX t).walk ((SX t).home k) d') ≠ 0#64 ∧
        lo32 ((SX t).slot ((SX t).walk ((SX t).home k) d')) ≠ k := by
    intro k
    obtain ⟨ds, h1, h2, -, h4⟩ := stop_path hok k
    exact ⟨ds, h1, h2, h4⟩
  obtain ⟨hfh, hfk⟩ := fill_find (X := SX t)
    (X' := SX ({ t with slots := t.slots.set j (sideWord h v), count := c } : SideImg)) rfl (fun i => hsl i) hj hor
    hpath (word_ne h0 hh hv32) (word_lo hh hv32) hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hok.lg_pos, hok.lg_le, ?_, hcocc, hcl, hok.limit_lt, ?_, ?_⟩
    · show (t.slots.set j (sideWord h v)).length = t.n
      rw [List.length_set]; exact hok.len
    · intro i hi hsi
      rw [hkey]
      split
      · exact h0
      · rename_i hij
        rw [hsl, if_neg hij] at hsi
        exact hok.key_pos i hi hsi
    · show t.base.toNat + 8 * (t.slots.set j (sideWord h v)).length < 2 ^ 64
      rw [List.length_set]; exact hok.wrap
  · intro i hi hsi
    rw [hkey]
    split
    · exact ⟨vh, hnh, hsmh⟩
    · rename_i hij
      rw [hsl, if_neg hij] at hsi
      exact hv.small i hi hsi
  · intro k vk hnk hsk
    by_cases hkh : k = h
    · subst hkh
      right
      refine ⟨v, ?_, hv0, ?_⟩
      · rw [get_SX, hfh]
        show (({ t with slots := t.slots.set j (sideWord k v), count := c } : SideImg).slot j).toNat / 2 ^ 32 = v
        rw [hsl, if_pos rfl]; exact word_val hh hv32
      · show (tm.map.insert k v)[k]? = some v
        simp
    · have hg : ({ t with slots := t.slots.set j (sideWord h v), count := c } : SideImg).get k = t.get k := by
        rw [get_SX, get_SX, hfk k hkh]
        cases hf : (SX t).find k with
        | none => rfl
        | some i =>
          obtain ⟨-, his, hil⟩ := XImg.find_spec hf
          have hij : i ≠ j := by
            intro he
            rcases hor with hz | hl
            · rw [← he] at hz; exact his hz
            · rw [← he, hil] at hl; exact hkh hl
          show (({ t with slots := t.slots.set j (sideWord h v), count := c } : SideImg).slot i).toNat / 2 ^ 32 =
            (t.slot i).toNat / 2 ^ 32
          rw [hsl, if_neg hij]
      have hm : (tm.put h v).get? k = tm.get? k := by
        show (tm.map.insert h v)[k]? = tm.map[k]?
        rw [Std.HashMap.getElem?_insert]
        have : (h == k) = false := by simpa using Ne.symm hkh
        rw [this]; rfl
      show (_ = 0 ∧ (tm.put h v).get? k = none) ∨ (∃ x, _ = x ∧ x ≠ 0 ∧ (tm.put h v).get? k = some x)
      rw [hg, hm]
      exact hv.get k vk hnk hsk
  · intro i i' hi hi' hsi hsi' hk
    rw [hkey, hkey] at hk
    have hold : ∀ i', i' < t.n → i' ≠ j → t.slot i' ≠ 0#64 → t.key i' = h → False := by
      intro i' hi' hne hsi' hk'
      have hf := (occ_found hv hc hi' hsi').2.2
      rw [hk'] at hf
      rcases hor with hz | hl
      · have hfn : (SX t).find h = none := XImg.find_none_of_stop (t := SX t) (by rw [hj]; exact hz)
        rw [hfn] at hf; cases hf
      · have hzj : t.slot j ≠ 0#64 := by
          intro hz
          have hz' : (SX t).slot j = 0#64 := hz
          rw [hz'] at hl
          exact h0 (by simpa [lo32, X86WP.Heap.fld] using hl.symm)
        have hf2 := (occ_found hv hc hjn hzj).2.2
        rw [key_lo, hl] at hf2
        rw [hf2] at hf
        cases hf
        exact hne rfl
    by_cases h1 : i = j <;> by_cases h2 : i' = j
    · exact h1.trans h2.symm
    · rw [if_pos h1, if_neg h2] at hk
      rw [hsl, if_neg h2] at hsi'
      exact (hold i' hi' h2 hsi' hk.symm).elim
    · rw [if_neg h1, if_pos h2] at hk
      rw [hsl, if_neg h1] at hsi
      exact (hold i hi h1 hsi hk).elim
    · rw [if_neg h1, if_neg h2] at hk
      rw [hsl, if_neg h1] at hsi
      rw [hsl, if_neg h2] at hsi'
      exact hv.uniq i i' hi hi' hsi hsi' hk

/-! ## The put -/

/-- **A put into a forgetting side table is the model's put of the second form** (`Memo.put2`): from a table
that views the model's memo `tm` with the model's count and the limit `lim`, the machine's `sidePut` of a 12-byte
node `h ↦ v` views the model's `tm.put2 st lim h v`, with its count and the same limit. -/
theorem sideView_put {st : Store} {tm : Memo Handle Handle} {lim : Nat} {t : SideImg}
    (hv : SideView st (fun k => tm.get? k) t) (hc : t.count = tm.smallCount st) (hl : t.limit = lim)
    {h v : Nat} (hs : st.smallAt h = true) (h0 : h ≠ 0) (hh : h < 2 ^ 32) (hv0 : v ≠ 0) (hv32 : v < 2 ^ 32) :
    SideView st (fun k => (tm.put2 st lim h v).get? k) (sidePut t h v) ∧
      (sidePut t h v).count = (tm.put2 st lim h v).smallCount st ∧ (sidePut t h v).limit = lim := by
  have hok := hv.ok
  obtain ⟨vh, hnh, hsmh⟩ := smallAt_node hs
  obtain ⟨-, -, -, hor, -⟩ := stop_path hok h
  have hjn : (SX t).stop h < t.n := XImg.stop_lt (SX t) h
  have hjl : (SX t).stop h < t.slots.length := by rw [hok.len]; exact hjn
  by_cases hz : t.slot ((SX t).stop h) = 0#64
  · have hfn : (SX t).find h = none := XImg.find_none_of_stop hz
    have hgn : tm.get? h = none := by
      rcases hv.get h vh hnh hsmh with ⟨-, hm⟩ | ⟨x, hx, hx0, -⟩
      · exact hm
      · exfalso
        have : t.get h = 0 := by rw [get_SX, hfn]
        omega
    by_cases hcl : t.count < t.limit
    · have hput2 : tm.put2 st lim h v = tm.put h v := by
        unfold Memo.put2
        rw [if_neg]
        rintro ⟨-, -, hle⟩
        omega
      rw [SP.sidePut_new t hz hcl, hput2]
      have hocc := occ_fill_new t (t.count + 1) hjn hjl hz (word_ne h0 hh hv32)
      refine ⟨view_fill hv hc hs h0 hh hv0 hv32 (t.count + 1) (by rw [hocc, hok.count]) (by omega) (Or.inl hz),
        ?_, hl⟩
      show t.count + 1 = _
      rw [Memo.smallCount_put_new hs hgn, hc]
    · have hput2 : tm.put2 st lim h v = tm := by
        unfold Memo.put2
        rw [if_pos ⟨hs, hgn, by omega⟩]
      rw [SP.sidePut_full t hz hcl, hput2]
      exact ⟨hv, hc, hl⟩
  · have hlh : lo32 ((SX t).slot ((SX t).stop h)) = h := hor.resolve_left hz
    obtain ⟨hsome, -, -⟩ := occ_found hv hc hjn hz
    rw [key_lo, hlh] at hsome
    have hput2 : tm.put2 st lim h v = tm.put h v := by
      unfold Memo.put2
      rw [if_neg]
      rintro ⟨-, hnone, -⟩
      rw [hnone] at hsome; cases hsome
    rw [SP.sidePut_hit t hz, hput2]
    have hocc := occ_fill_hit t t.count hjl hz (word_ne h0 hh hv32)
    refine ⟨view_fill hv hc hs h0 hh hv0 hv32 t.count (by rw [hocc, hok.count]) hok.limit (Or.inr hlh), ?_, hl⟩
    show t.count = _
    rw [Memo.smallCount_put_old (by rw [Option.ne_none_iff_isSome]; exact hsome), hc]

end ConLecheX86.F2.Prove.Kept.SideViewPut
