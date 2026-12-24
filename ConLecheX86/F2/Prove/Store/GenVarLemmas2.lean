import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

/-! ## The placement and the size of a chunk in units -/

theorem var_small {v : Node} (hv : genVar v = true) : v.small = false :=
  GenChunkMk.small_of_genVar hv

theorem var_units {v : Node} (hv : genVar v = true) : v.units = 2 * v.words :=
  GenChunkMk.units_of_big (var_small hv)

/-- A chunk at an even top is placed at the top (`st_gen_var` does not align). -/
theorem var_place {v : Node} (hv : genVar v = true) {top : Nat} (he : top % 2 = 0) : placeU top v = top := by
  unfold placeU; rw [var_small hv]; simp only [Bool.false_eq_true, ite_false]; omega

/-! ## The key tag byte of the candidate -/

/-- The key tag of the candidate: the low byte of unit `c + 2 o` (the header unit for a string or a level list,
unit `c + 6`, word 3 = `T_NAT`, for a big literal). -/
theorem cand_tag {st : Store} {us : List (BitVec 32)} {c : Nat} {v : Node} (hc : CandOK st us c v)
    (hv : genVar v = true) : fld (hdrAt us (c + 2 * genOff v)) 0 8 = genKeyTag v := by
  rcases var_cases hv with ⟨n, rfl, hn⟩ | ⟨us', rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨-, -, h3⟩ := hc.big n rfl
    have hlo := fld_u64At_loU us (c + 6)
    rw [h3] at hlo
    show fld (hdrAt us (c + 6)) 0 8 = 29
    unfold fld
    rw [toNat_hdrAtU, ← hlo]
    rfl
  · have := hc.hdr.tag
    show fld (hdrAt us c) 0 8 = 21
    rw [this]; rfl
  · have := hc.hdr.tag
    show fld (hdrAt us c) 0 8 = 28
    rw [this]; rfl
  · have := hc.hdr.tag
    show fld (hdrAt us c) 0 8 = 28
    rw [this]; rfl

/-! ## The probe of a chunk: the node at an occupied slot, hit, next, the read bound -/

/-- The tag byte of a live node (the header unit's low byte, `ArenaOK2`'s `HdrOK`). -/
theorem tag_of_live2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : fld (hdrAt us h) 0 8 = tagOf v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact (har.node h ent hent).1.tag

/-- An occupied slot whose low half is `hash32 v` and whose node has the candidate's first tag holds a chunk of
`v`'s kind, live, inside the arena below the top (in units), with its key part in place. -/
theorem occ_var {st : Store} {t : GenImg} {us : List (BitVec 32)} {c : Nat} {v : Node}
    (hg : GenOKx st t) (hwf : st.WF2) (har : ArenaOK2 st us) (hp : PayloadOK2 st us) (hc : CandOK st us c v)
    (hv : genVar v = true) {i : Nat} (hi : i < t.n) (hs : t.slot i ≠ 0#64)
    (hh : (t.slot i).toNat % 2 ^ 32 = hash32 v)
    (htag : fld (hdrAt us (t.hdl i)) 0 8 = fld (hdrAt us c) 0 8) :
    ∃ w, st.node? (t.hdl i) = some w ∧ genVar w = true ∧ tagOf w = tagOf v ∧ genOff w = genOff v ∧
      w.fits = true ∧ 1 ≤ t.hdl i ∧ t.hdl i < 2 ^ 32 ∧ t.hdl i + w.units ≤ st.top ∧
      ChunkKeyAt2 us (t.hdl i) w := by
  obtain ⟨w, hw, -, hsw⟩ := hg.sound i hi hs
  have hb := handle_bounds hwf.toWF hw
  simp only [Handle] at hb
  have hlow : hash32 w = hash32 v := by rw [← hh, hsw, slotWord_low hb.2]
  have hvw : genVar w = true := by
    have h1 : hash32 v / 2 ^ 31 = 1 := by rw [hash32_class]; exact hv
    rw [← hash32_class w, hlow]
    exact h1
  have htw : tagOf w = tagOf v := (tag_of_live2 har hw).symm.trans (htag.trans hc.hdr.tag)
  have hsp := GenChunkMk.gen_span2 hwf hw
  exact ⟨w, hw, hvw, htw, (var_tag hv hvw htw).1, fits_of_live hwf.toWF hw, hb.1, hb.2, hsp.2,
    hp.key2 _ _ hw hvw⟩

/-- A HIT: the slot's hash, the node's first tag and every key word are the candidate's, so the slot holds `v`. -/
theorem GenOKx.hit_var {st : Store} {t : GenImg} {us : List (BitVec 32)} {c : Nat} {v : Node}
    (hg : GenOKx st t) (hwf : st.WF2) (har : ArenaOK2 st us) (hp : PayloadOK2 st us) (hc : CandOK st us c v)
    (hv : genVar v = true) (hfit : v.fits = true) (hbv : VarBounds v) {i : Nat} (hi : i < t.n)
    (hs : t.slot i ≠ 0#64) (hh : (t.slot i).toNat % 2 ^ 32 = hash32 v)
    (htag : fld (hdrAt us (t.hdl i)) 0 8 = fld (hdrAt us c) 0 8)
    (hkw : ∀ j, j < (genKeyWords v).length →
      u64At us (t.hdl i + 2 * (genOff v + 1 + j)) = u64At us (c + 2 * (genOff v + 1 + j))) :
    st.node? (t.hdl i) = some v := by
  obtain ⟨w, hw, hvw, htw, hoff, hfw, -, -, -, hkey⟩ := occ_var hg hwf har hp hc hv hi hs hh htag
  have hkv := hc.key
  have hl0 : (genKeyWords w).getD 0 0#64 = (genKeyWords v).getD 0 0#64 := by
    rw [← hkey 0 (var_klen_pos hvw), ← hkv 0 (var_klen_pos hv), hoff]
    exact hkw 0 (var_klen_pos hv)
  have hwd := var_words_of_len hv hvw htw hfit hfw hl0
  have hlen : (genKeyWords w).length = (genKeyWords v).length := by
    have := var_span hv
    have := var_span hvw
    omega
  have hkeq : genKeyWords w = genKeyWords v := by
    apply List.ext_getElem hlen
    intro j h1 h2
    have e1 := hkey j h1
    have e2 := hkv j h2
    have e3 := hkw j h2
    rw [hoff] at e1
    rw [getD_of_lt h1] at e1
    rw [getD_of_lt h2] at e2
    rw [← e1, ← e2, e3]
  rw [← var_inj hv hvw htw hfit hfw hbv (varBounds_of_live hwf.toWF hw) hkeq]
  exact hw

/-- A NEXT: one of the compares failed, so the slot does not hold `v`. -/
theorem GenOKx.next_var {st : Store} {t : GenImg} {us : List (BitVec 32)} {c : Nat} {v : Node}
    (hg : GenOKx st t) (hwf : st.WF2) (har : ArenaOK2 st us) (hp : PayloadOK2 st us) (hc : CandOK st us c v)
    (hv : genVar v = true) {i : Nat} (hi : i < t.n) (hs : t.slot i ≠ 0#64)
    (hne : (t.slot i).toNat % 2 ^ 32 ≠ hash32 v ∨ fld (hdrAt us (t.hdl i)) 0 8 ≠ fld (hdrAt us c) 0 8 ∨
      ∃ j, j < (genKeyWords v).length ∧
        u64At us (t.hdl i + 2 * (genOff v + 1 + j)) ≠ u64At us (c + 2 * (genOff v + 1 + j))) :
    st.node? (t.hdl i) ≠ some v := by
  intro hv'
  obtain ⟨w, hw, -, hsw⟩ := hg.sound i hi hs
  have hvv : w = v := Option.some.inj (hw.symm.trans hv')
  subst hvv
  have hb := handle_bounds hwf.toWF hw
  simp only [Handle] at hb
  rcases hne with h | h | ⟨j, hj, h⟩
  · exact h (by rw [hsw, slotWord_low hb.2])
  · exact h ((tag_of_live2 har hw).trans hc.hdr.tag.symm)
  · exact h ((hp.key2 _ _ hw hv j hj).trans (hc.key j hj).symm)

/-- The compare loop reads inside the node: the two units of word `o + 1 + j` of the node at the slot are below the
top, when it is the length word (`j = 0`) or the length words are equal. -/
theorem cmp_bound {st : Store} {t : GenImg} {us : List (BitVec 32)} {c : Nat} {v : Node}
    (hg : GenOKx st t) (hwf : st.WF2) (har : ArenaOK2 st us) (hp : PayloadOK2 st us) (hc : CandOK st us c v)
    (hv : genVar v = true) (hfit : v.fits = true) {i : Nat} (hi : i < t.n)
    (hs : t.slot i ≠ 0#64) (hh : (t.slot i).toNat % 2 ^ 32 = hash32 v)
    (htag : fld (hdrAt us (t.hdl i)) 0 8 = fld (hdrAt us c) 0 8) {j : Nat}
    (hj : genOff v + 1 + j < v.words)
    (h0 : j = 0 ∨ u64At us (t.hdl i + 2 * (genOff v + 1 + 0)) = u64At us (c + 2 * (genOff v + 1 + 0))) :
    t.hdl i + 2 * (genOff v + 1 + j) + 2 ≤ st.top := by
  obtain ⟨w, hw, hvw, htw, hoff, hfw, -, -, hsp, hkey⟩ := occ_var hg hwf har hp hc hv hi hs hh htag
  have hsw := var_span hvw
  have huw := var_units hvw
  rcases h0 with rfl | h0
  · have := var_klen_pos hvw
    omega
  · have hl0 : (genKeyWords w).getD 0 0#64 = (genKeyWords v).getD 0 0#64 := by
      rw [← hkey 0 (var_klen_pos hvw), ← hc.key 0 (var_klen_pos hv), hoff]
      exact h0
    have := var_words_of_len hv hvw htw hfit hfw hl0
    omega

/-! ## The fields of a new chunk from its key words (`FieldsOK2` of strings and level lists) -/

/-- The unit `J + b` (`b` 0 or 1) of a 64-bit word at unit `J`: the word's half `b`. -/
theorem unit_of_u64At (us : List (BitVec 32)) (J b : Nat) (hb : b < 2) :
    (u64At us J).toNat / 2 ^ (32 * b) % 2 ^ 32 = (us.getD (J + b) 0).toNat := by
  rw [toNat_u64AtU]
  have h0 := (us.getD J 0).isLt
  have h1 := (us.getD (J + 1) 0).isLt
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]
    omega
  · simp only [Nat.mul_one]
    omega

/-- The fields of a chunk (`FieldsOK2`) from its key words. -/
theorem fieldsOK2_of_key {us : List (BitVec 32)} {h : Nat} {v : Node} (hv : genVar v = true)
    (hk : ChunkKeyAt2 us h v) (hb : VarBounds v) : FieldsOK2 us h v := by
  rcases var_cases hv with ⟨n, rfl, hn⟩ | ⟨ls, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩
  · intro hlt
    omega
  · have h0 := hk 0 (by simp [genKeyWords])
    have e0 : h + 2 * (genOff (.ls ls) + 1 + 0) = h + 2 := by show h + 2 * (0 + 1 + 0) = h + 2; omega
    rw [e0] at h0
    refine ⟨h0, ?_⟩
    intro i hi
    have hlen : i / 2 + 1 < (genKeyWords (.ls ls)).length := by
      simp only [genKeyWords, List.length_cons, gen_pairs_length]
      omega
    have h1 := hk (i / 2 + 1) hlen
    have e1 : h + 2 * (genOff (.ls ls) + 1 + (i / 2 + 1)) = h + 4 + 2 * (i / 2) := by
      show h + 2 * (0 + 1 + (i / 2 + 1)) = h + 4 + 2 * (i / 2); omega
    have e2 : (genKeyWords (.ls ls)).getD (i / 2 + 1) 0#64 = (pairs ls).getD (i / 2) 0#64 := rfl
    rw [e1, e2] at h1
    have hu := unit_of_u64At us (h + 4 + 2 * (i / 2)) (i % 2) (Nat.mod_lt _ (by decide))
    rw [h1, pairs_getD ls hb i hi] at hu
    have e3 : h + 4 + 2 * (i / 2) + i % 2 = h + 4 + i := by omega
    rw [e3] at hu
    exact hu.symm
  · have h0 := hk 0 (by simp [genKeyWords])
    have e0 : h + 2 * (genOff (.s x) + 1 + 0) = h + 2 := by show h + 2 * (0 + 1 + 0) = h + 2; omega
    rw [e0] at h0
    refine ⟨h0, ?_⟩
    intro j hj
    have hlen : j + 1 < (genKeyWords (.s x)).length := by
      simp only [genKeyWords, List.length_cons]
      rw [gen_chunk8_length _ _ (Nat.le_refl _), gen_utf8Bytes_length]
      omega
    have h1 := hk (j + 1) hlen
    have e1 : h + 2 * (genOff (.s x) + 1 + (j + 1)) = h + 4 + 2 * j := by
      show h + 2 * (0 + 1 + (j + 1)) = h + 4 + 2 * j; omega
    have e2 : (genKeyWords (.s x)).getD (j + 1) 0#64 = (chunk8 (utf8Bytes x)).getD j 0#64 := rfl
    rw [e1, e2] at h1
    rw [h1, chunk8_getD j _ (by rw [gen_utf8Bytes_length]; exact hj), leNat_eq, utf8Bytes_eq]
  · have h0 := hk 0 (by simp [genKeyWords])
    have e0 : h + 2 * (genOff (.bs b) + 1 + 0) = h + 2 := by show h + 2 * (0 + 1 + 0) = h + 2; omega
    rw [e0] at h0
    refine ⟨h0, ?_⟩
    intro j hj
    have hbl : b.data.toList.length = b.size := Array.length_toList
    have hlen : j + 1 < (genKeyWords (.bs b)).length := by
      simp only [genKeyWords, List.length_cons]
      rw [gen_chunk8_length _ _ (Nat.le_refl _), hbl]
      omega
    have h1 := hk (j + 1) hlen
    have e1 : h + 2 * (genOff (.bs b) + 1 + (j + 1)) = h + 4 + 2 * j := by
      show h + 2 * (0 + 1 + (j + 1)) = h + 4 + 2 * j; omega
    have e2 : (genKeyWords (.bs b)).getD (j + 1) 0#64 = (chunk8 b.data.toList).getD j 0#64 := rfl
    rw [e1, e2] at h1
    rw [h1, chunk8_getD j _ (by rw [hbl]; exact hj), leNat_eq, byteArray_toList]

/-! ## The miss: the new image -/

/-- The arena image after the miss path of `st_gen_var` (second form): unit `top + 1` (the candidate's header word's
high half) gets `y` (the code writes `hash32` there: `movl %r10d, 4(%r9)`), the top moves past the chunk in units
(`leaq (%rdx,%rdi,2), %rcx`). -/
def varImg2 (img : StoreImg2) (v : Node) (y : BitVec 32) : StoreImg2 :=
  { img with us := img.us.set (img.top + 1) y, top := img.top + v.units }

theorem Grow2.var (img : StoreImg2) (v : Node) (y : BitVec 32) : Grow2 img (varImg2 img v y) := by
  refine ⟨List.length_set .., ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · intro m hm
    exact getD_set_ne2 (by omega)
  · show img.top ≤ img.top + v.units
    omega

/-- The key part of the candidate is kept by the store into unit `c + 1` (it starts at unit `c + 2`). -/
theorem key_set2 {us : List (BitVec 32)} {c : Nat} {v : Node} {y : BitVec 32} (hk : ChunkKeyAt2 us c v) :
    ChunkKeyAt2 (us.set (c + 1) y) c v := by
  intro j hj
  rw [u64At_set_neU _ _ (by omega) (by omega)]
  exact hk j hj

theorem ArenaOK2.insert_var {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {v : Node}
    (hv : genVar v = true) (hk : ChunkKeyAt2 us st.top v) (hb : VarBounds v) {st' : Store}
    (hst' : st'.nodes = st.nodes.insert st.top ⟨v, hdrOf st v⟩)
    (hcap : st'.cap = st.cap)
    (hres : ∀ h, st'.resBit h = (if h = st.top then st.resOf v else st.resBit h))
    (hw : HdrOK (hdrAt us st.top) v (hdrOf st v) (st.resOf v)) (hfvr : FvrW (hdrAt us st.top) us v)
    (y : BitVec 32) :
    ArenaOK2 st' (us.set (st.top + 1) y) := by
  have hlen := har.len
  have h2 := hwf.top_two
  have hold : ∀ m, m < st.top + 1 → (us.set (st.top + 1) y).getD m 0 = us.getD m 0 :=
    fun m hm => getD_set_ne2 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_set, hlen, hcap]
  · rw [hold 0 (by omega)]; exact har.unit0
  · rw [hold 1 (by omega)]; exact har.unit1
  · intro h ent hent
    rw [nodes_insert hst'] at hent
    by_cases hh : h = st.top
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      show HdrOK (hdrAt (us.set (st.top + 1) y) st.top) v (hdrOf st v) (st'.resBit st.top) ∧
        FieldsOK2 (us.set (st.top + 1) y) st.top v
      refine ⟨?_, ?_⟩
      · rw [hdrAt_set_neU _ _ (by omega), hres]
        simpa using hw
      · exact fieldsOK2_of_key hv (key_set2 hk) hb
    · simp only [hh, ite_false] at hent
      have hsp := hwf.span h ent hent
      have hwd' := Node.units_pos ent.node
      simp only [Handle] at hsp
      obtain ⟨hH, hF⟩ := har.node h ent hent
      refine ⟨?_, ?_⟩
      · rw [hdrAt_set_neU _ _ (by omega), hres h]
        simpa [hh] using hH
      · exact fieldsOK2_of_eq (fun m hm => hold m (by omega)) hF
  · intro h ent hent
    rw [nodes_insert hst'] at hent
    by_cases hh : h = st.top
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      exact FvrW.congr (by rw [hdrAt_set_neU _ _ (by omega)]) (fvrKids_of_genVar hv) hfvr
    · simp only [hh, ite_false] at hent
      exact har.fvr_old hwf.toWF (fun m hm => hold m (by omega)) hent

theorem PayloadOK2.insert_var {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (hp : PayloadOK2 st us)
    {v : Node} (hv : genVar v = true) (hc : CandOK st us st.top v) {st' : Store}
    (hnode' : ∀ g, st'.node? g = if g = st.top then some v else st.node? g) (y : BitVec 32) :
    PayloadOK2 st' (us.set (st.top + 1) y) := by
  have hold : ∀ m, m < st.top + 1 → (us.set (st.top + 1) y).getD m 0 = us.getD m 0 :=
    fun m hm => getD_set_ne2 (by omega)
  have hfx := var_not_fixed hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g v' hv' hf'
    rw [hnode'] at hv'
    by_cases hg : g = st.top
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      rw [hfx] at hf'
      cases hf'
    · rw [ite_eq_right hg] at hv'
      obtain ⟨h1, h3⟩ := hp.fixW2 g v' hv' hf'
      have hs := GenChunkMk.gen_span2 hwf hv'
      have h2' := gen_two_le_words v'
      have hu := GenChunkMk.units_of_big (GenChunkMk.small_of_genFixed hf')
      refine ⟨by rw [u64At_congr (fun m hm => hold m (by simp only [Handle] at *; omega))]; exact h1,
        fun hk => ?_⟩
      have h4 := genKey3_words hk
      rw [u64At_congr (fun m hm => hold m (by simp only [Handle] at *; omega))]
      exact h3 hk
  · intro g v' hv' hvv
    rw [hnode'] at hv'
    by_cases hg : g = st.top
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      subst hg
      exact key_set2 hc.key
    · rw [ite_eq_right hg] at hv'
      have hk := hp.key2 g v' hv' hvv
      have hs := GenChunkMk.gen_span2 hwf hv'
      have hcs := gen_chunk_span hvv
      have hu := var_units hvv
      intro j hj
      rw [u64At_congr (fun m hm => hold m (by simp only [Handle] at *; omega))]
      exact hk j hj
  · intro g n hv' hbig
    rw [hnode'] at hv'
    by_cases hg : g = st.top
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      subst hg
      obtain ⟨h1, -, h3⟩ := hc.big n rfl
      rw [u64At_set_neU _ _ (by omega) (by omega), u64At_set_neU _ _ (by omega) (by omega)]
      exact ⟨h1, h3⟩
    · rw [ite_eq_right hg] at hv'
      obtain ⟨h1, h3⟩ := hp.bigLink2 g n hv' hbig
      have hs := GenChunkMk.gen_span2 hwf hv'
      rw [GenChunkMk.units_natLit_big hbig] at hs
      rw [u64At_congr (fun m hm => hold m (by simp only [Handle] at *; omega)),
        u64At_congr (fun m hm => hold m (by simp only [Handle] at *; omega))]
      exact ⟨h1, h3⟩
  · intro g v' hv'
    rw [hnode'] at hv'
    by_cases hg : g = st.top
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      subst hg
      rw [hdrAt_set_neU _ _ (by omega)]
      exact hc.natBit
    · rw [ite_eq_right hg] at hv'
      have hs := GenChunkMk.gen_span2 hwf hv'
      have hu := Node.units_pos v'
      rw [hdrAt_set_neU _ _ (by simp only [Handle] at *; omega)]
      exact hp.natBit2 g v' hv'

theorem StoreImgOK2.miss_var {st : Store} {img : StoreImg2} {t : GenImg} (hok : StoreImgOK2 st img)
    (hg : GenOKx st t) (hp : PayloadOK2 st img.us) {v : Node} (hv : genVar v = true) (hkids : st.KidsOK v)
    (hfit : v.fits = true) (hc : CandOK st img.us img.top v) (he : img.top % 2 = 0)
    (habs : ∀ h, st.node? h ≠ some v) (hroom : st.top + v.units ≤ st.cap) (y : BitVec 32)
    {d : Nat} (hz : t.slot (t.way v d) = 0#64)
    (hnz : ∀ e, e < d → t.slot (t.way v e) ≠ 0#64) (hlim : t.count < t.limit) :
    ∃ st', st.intern2 v = some (st.top, st') ∧ StoreImgOK2 st' (varImg2 img v y) ∧
      GenOKx st' (t.put (t.way v d) (slotWord v st.top)) ∧ PayloadOK2 st' (varImg2 img v y).us := by
  have hwf2 := hok.wf2
  have hwf := hok.wf
  have htopimg := hok.top
  have hcap := hwf2.cap_le
  have hplace : placeU st.top v = st.top := var_place hv (by rw [← htopimg]; exact he)
  have hidx : st.index[v]? = none := by
    cases hi : st.index[v]? with
    | none => rfl
    | some h => exact absurd ((hwf.index _ _).mp hi) (habs h)
  obtain ⟨⟨h0, st0⟩, hi⟩ : ∃ p, st.intern2 v = some p := by
    cases hc' : st.intern2 v with
    | none =>
      obtain ⟨-, h2⟩ := ConLecheX86.Link.intern2_none hc'
      rw [hfit, hplace] at h2
      simp only [Bool.true_eq_false, false_or] at h2
      omega
    | some p => exact ⟨p, rfl⟩
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx', -⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hidx] at hidx'; cases hidx'
  rw [hplace] at hi
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern2_spec_WF2 hwf2 hkids hi
  have hnodes : (ConLecheX86.Link.addNode2 st v).nodes = st.nodes.insert st.top ⟨v, hdrOf st v⟩ := by
    rw [show (ConLecheX86.Link.addNode2 st v).nodes = st.nodes.insert (placeU st.top v) ⟨v, hdrOf st v⟩ from rfl,
      hplace]
  have hnode' : ∀ g, (ConLecheX86.Link.addNode2 st v).node? g =
      if g = st.top then some v else st.node? g := by
    intro g
    unfold Store.node?
    rw [nodes_insert hnodes]
    split <;> rfl
  have hres : ∀ g, (ConLecheX86.Link.addNode2 st v).resBit g =
      (if g = st.top then st.resOf v else st.resBit g) := by
    intro g
    unfold Store.resBit
    by_cases hh : g = st.top
    · subst hh
      by_cases hr : st.resOf v = true
      · simp [ConLecheX86.Link.addNode2, hplace, hr]
      · simp [ConLecheX86.Link.addNode2, hplace, hr]
    · have hb : (st.top == g) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => hh e.symm
      simp only [hh, ite_false, ConLecheX86.Link.addNode2, hplace]
      split
      · simp only [Std.HashSet.contains_insert, hb, Bool.false_or]
      · simp only [Std.HashSet.contains_erase, hb, Bool.not_false, Bool.true_and]
  have hold : ∀ h v', st.node? h = some v' → (ConLecheX86.Link.addNode2 st v).node? h = some v' :=
    fun _ _ hv => hX.node? hv
  have hnew : ∀ (kf : Node → Option (BitVec 64)), kf v = none →
      ∀ h v', (ConLecheX86.Link.addNode2 st v).node? h = some v' → st.node? h = some v' ∨ kf v' = none := by
    intro kf hkf h v' hv'
    rw [hnode'] at hv'
    split at hv'
    · obtain rfl := Option.some.inj hv'
      exact Or.inr hkf
    · exact Or.inl hv'
  obtain ⟨kA, kL, kP⟩ := keys_none_of_var hv
  have hin := var_inGen hv
  have hbv := varBounds_of_kids hwf hkids
  have hu := Node.units_pos v
  refine ⟨_, hi, ?_, ?_, ?_⟩
  · refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_trans hok.floor (Nat.le_add_right _ _), hok.tie_made hnode' (Nat.le_of_eq htopimg)⟩
    · show ArenaOK2 _ (img.us.set (img.top + 1) y)
      rw [htopimg]
      rw [htopimg] at hc
      exact ArenaOK2.insert_var hwf2 hok.arena hv hc.key hbv hnodes rfl hres hc.hdr (FvrW.of_genVar hv hc.natBit hc.natCls) y
    · show img.top + v.units = placeU st.top v + v.units
      rw [htopimg, hplace]
    · show img.limit = st.cap
      exact hok.limit
    · exact hok.tapp.add_other hold (hnew _ kA)
    · exact hok.tlam.add_other hold (hnew keyLam kL)
    · exact hok.tpi.add_other hold (hnew keyPi kP)
    · refine BehindOK.add hwf2 hok.behind (v0 := v) (by rw [hplace]; exact hnode') rfl
        (by rw [hplace, hok.arena.len]; omega) (Grow2.var img v y).len (fun m hm => ?_) (by rw [hplace]; omega)
      exact (Grow2.var img v y).old m (by rw [htopimg]; exact hm)
  · exact GenOKx.put_fix hg hwf hin hnode' (by omega) hz hnz hlim
  · show PayloadOK2 _ (img.us.set (img.top + 1) y)
    rw [htopimg]
    rw [htopimg] at hc
    exact PayloadOK2.insert_var hwf2 hp hv hc hnode' y

/-- The cache words of the new chunk are zero (a big literal's word 2, units `top + 4`, `top + 5`, from the
candidate). -/
theorem fresh_var {st : Store} {img : StoreImg2} {v : Node} (hv : genVar v = true)
    (hc : CandOK st img.us img.top v) (y : BitVec 32) :
    ∀ k ∈ freshW v, Fresh02 img (varImg2 img v y) img.top k := by
  intro k hk _
  unfold freshW at hk
  rw [var_not_fixed hv] at hk
  rcases var_cases hv with ⟨n, rfl, -⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩
  · simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at hk
    subst hk
    show u64At (img.us.set (img.top + 1) y) (img.top + 2 * 2) = 0
    rw [u64At_set_neU _ _ (by omega) (by omega)]
    exact (hc.big n rfl).2.1
  all_goals simp at hk

end ConLecheX86.F2.Prove.Store.GenVar
