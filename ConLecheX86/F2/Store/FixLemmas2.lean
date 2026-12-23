import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable {st : Store}

/-! ## Header fields in the low unit -/

/-- A field inside bits 0..31 of a 64-bit word is the same field of the word's low unit, zero-extended. -/
theorem fld_low2 (w : BitVec 64) (lo n : Nat) (hlo : lo + n ≤ 32) :
    fld ((w.extractLsb' 0 32).setWidth 64) lo n = fld w lo n := by
  unfold fld
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h32 : w.toNat % 2 ^ 32 < 2 ^ 64 := by have := Nat.mod_lt w.toNat (show 0 < 2 ^ 32 by decide); omega
  have hk : (2 : Nat) ^ 32 = 2 ^ lo * 2 ^ (32 - lo) := by rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.mod_eq_of_lt h32, hk, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

/-- The header unit of a header word: `HdrOK` reads bits 0..31 only. -/
theorem HdrOK.low2 {w : BitVec 64} {v : Node} {hd : Hdr} {res : Bool} (h : HdrOK w v hd res) :
    HdrOK ((w.extractLsb' 0 32).setWidth 64) v hd res := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fld_low2 w 0 8 (by omega)]; exact h1
  · rw [fld_low2 w 8 1 (by omega)]; exact h2
  · rw [fld_low2 w 9 1 (by omega)]; exact h3
  · rw [fld_low2 w 10 1 (by omega)]; exact h4
  · rw [fld_low2 w 16 16 (by omega)]; exact h5

/-- The F_BIGNAT bit (bit 11) is in the header unit. -/
theorem NatBitOK.low2 {w : BitVec 64} {v : Node} (h : NatBitOK w v) :
    NatBitOK ((w.extractLsb' 0 32).setWidth 64) v := by
  rcases v with ((_|_|_|_|_|_|_|_|n|_|_)|_|_|_|_) <;> simp only [NatBitOK] at h ⊢
  rw [fld_low2 w 11 1 (by omega)]
  exact h

/-! ## T_GEN's nodes are not 12-byte nodes -/

theorem inGen_not_small2 {v : Node} (h : inGen v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp_all [inGen, genFixed, genVar, Node.small]

theorem gen_units2 {v : Node} (h : inGen v = true) : v.units = 2 * v.words := by
  unfold Node.units; rw [inGen_not_small2 h]; rfl

/-! ## The units after the miss path (`fixWs2`) -/

/-- A 64-bit word of a unit list is not changed by a set of another unit. -/
theorem u64At_set_ne2 {l : List (BitVec 32)} {i j : Nat} {x : BitVec 32} (h0 : i ≠ j) (h1 : i ≠ j + 1) :
    u64At (l.set i x) j = u64At l j := by
  unfold u64At; rw [getD_set_ne2 h1, getD_set_ne2 h0]

/-- The units below the old top are kept. -/
theorem fixWs2_old {us : List (BitVec 32)} {top m : Nat} {v : Node} {w : BitVec 64} (hm : m < top) :
    (fixWs2 us top v w).getD m 0 = us.getD m 0 := by
  have hp := top_le_place top v
  simp only [fixWs2]
  split
  · rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega),
      getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega),
      getD_set_ne2 (by omega)]
  · rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega),
      getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]

/-- The header unit at the placement is the header word's low half. -/
theorem fixWs2_hdr {us : List (BitVec 32)} {top : Nat} {v : Node} {w : BitVec 64}
    (hc : placeU top v + 1 < us.length) :
    (fixWs2 us top v w).getD (placeU top v) 0 = w.extractLsb' 0 32 := by
  simp only [fixWs2]
  split
  · rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega),
      getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
    exact getD_set_self2 (by simp only [List.length_set]; omega)
  · rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega),
      getD_set_ne2 (by omega)]
    exact getD_set_self2 (by simp only [List.length_set]; omega)

/-- Word 1 at the placement. -/
theorem fixWs2_w1 {us : List (BitVec 32)} {top : Nat} {v : Node} {w : BitVec 64}
    (hc : placeU top v + 3 < us.length) : u64At (fixWs2 us top v w) (placeU top v + 2) = genW1 v := by
  simp only [fixWs2]
  split
  · rw [u64At_set_ne2 (by omega) (by omega), u64At_set_ne2 (by omega) (by omega),
      u64At_set_ne2 (by omega) (by omega), u64At_set_ne2 (by omega) (by omega)]
    exact u64At_set_halvesU _ _ _ (by simp only [List.length_set]; omega)
  · rw [u64At_set_ne2 (by omega) (by omega), u64At_set_ne2 (by omega) (by omega)]
    exact u64At_set_halvesU _ _ _ (by simp only [List.length_set]; omega)

/-- The cache word (word 2) at the placement is 0. -/
theorem fixWs2_w2 {us : List (BitVec 32)} {top : Nat} {v : Node} {w : BitVec 64}
    (hc : placeU top v + 5 < us.length) : u64At (fixWs2 us top v w) (placeU top v + 4) = 0 := by
  simp only [fixWs2]
  split
  · rw [u64At_set_ne2 (by omega) (by omega), u64At_set_ne2 (by omega) (by omega),
      u64At_pair_setU _ _ _ _ (by simp only [List.length_set]; omega)]
    rfl
  · rw [u64At_pair_setU _ _ _ _ (by simp only [List.length_set]; omega)]
    rfl

/-- Word 3 at the placement, for a four-word node. -/
theorem fixWs2_w3 {us : List (BitVec 32)} {top : Nat} {v : Node} {w : BitVec 64} (h4 : v.words = 4)
    (hc : placeU top v + 7 < us.length) : u64At (fixWs2 us top v w) (placeU top v + 6) = genW3 v := by
  simp only [fixWs2, h4, ite_true]
  exact u64At_set_halvesU _ _ _ (by simp only [List.length_set]; omega)

/-- The pad unit `top` is 0 when the node is placed above it. -/
theorem fixWs2_pad {us : List (BitVec 32)} {top : Nat} {v : Node} {w : BitVec 64} (hp : top < placeU top v)
    (ht : top < us.length) : (fixWs2 us top v w).getD top 0 = 0 := by
  simp only [fixWs2]
  split
  · rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega),
      getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
    exact getD_set_self2 ht
  · rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega),
      getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
    exact getD_set_self2 ht

/-- **The arena image grows**. -/
theorem Grow2.fix (img : StoreImg2) (v : Node) (w : BitVec 64) (hf : genFixed v = true) :
    Grow2 img (fixImg2 img v w) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact fixWs2_length _ _ _ _
  · intro m hm
    exact fixWs2_old hm
  · show img.top ≤ placeU img.top v + v.units
    have := top_le_place img.top v
    omega

theorem nodes_insert2 {st st' : Store} {p : Nat} {e : Entry} (hst' : st'.nodes = st.nodes.insert p e) (h : Nat) :
    st'.nodes[h]? = if h = p then some e else st.nodes[h]? := by
  rw [hst', Std.HashMap.getElem?_insert]
  by_cases hh : h = p
  · subst hh; simp
  · have : (p == h) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hh e.symm
    simp only [this, hh]; rfl

/-- The fields of a fixed node from its key words. -/
theorem fieldsOK2_of_gen {us : List (BitVec 32)} {h : Nat} {v : Node} (hf : genFixed v = true)
    (h1 : u64At us (h + 2) = genW1 v) (h3 : genKey3 v = true → u64At us (h + 6) = genW3 v) :
    FieldsOK2 us h v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp only [genFixed, Bool.false_eq_true] at hf <;>
    simp only [genKey3, genW1, genW3, Bool.false_eq_true, false_implies, true_implies] at h1 h3 <;>
    simp only [FieldsOK2] <;>
    first | exact h1 | exact ⟨h1, h3⟩ | exact fun _ => h1 | trivial

theorem FvrW.or_high {w : BitVec 64} {us : List (BitVec 32)} {v : Node} (hlt : w.toNat < 2 ^ 32) (h : FvrW w us v)
    (x : Nat) (hx : x < 2 ^ 32) : FvrW (w ||| BitVec.ofNat 64 (x * 2 ^ 32)) us v :=
  FvrW.of_word (by rw [fld_or_high hlt hx 11 1 (by omega)]) h

/-- **The arena after the miss path**: the node at the placement. -/
theorem ArenaOK2.insert_fix {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {v : Node}
    (hf : genFixed v = true) {st' : Store}
    (hst' : st'.nodes = st.nodes.insert (placeU st.top v) ⟨v, hdrOf st v⟩)
    (hcap : st'.cap = st.cap) (hroom : placeU st.top v + v.units ≤ st.cap)
    (hres : ∀ h, st'.resBit h = (if h = placeU st.top v then st.resOf v else st.resBit h))
    {w : BitVec 64} (hw : HdrOK w v (hdrOf st v) (st.resOf v)) (hfvr : FvrW w us v) (hk : st.KidsOK v) :
    ArenaOK2 st' (fixWs2 us st.top v w) := by
  have hlen := har.len
  have h2 := hwf.top_two
  have hpl := top_le_place st.top v
  have hin : inGen v = true := by simp [inGen, hf]
  have hu := gen_units2 hin
  have hwd := genFixed_words hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fixWs2_length, hlen, hcap]
  · rw [fixWs2_old (by omega)]; exact har.unit0
  · rw [fixWs2_old (by omega)]; exact har.unit1
  · intro h ent hent
    rw [nodes_insert2 hst'] at hent
    by_cases hh : h = placeU st.top v
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      show HdrOK (hdrAt (fixWs2 us st.top v w) (placeU st.top v)) v (hdrOf st v) (st'.resBit (placeU st.top v)) ∧
        FieldsOK2 (fixWs2 us st.top v w) (placeU st.top v) v
      refine ⟨?_, ?_⟩
      · unfold hdrAt
        rw [fixWs2_hdr (by omega), hres]
        simpa using HdrOK.low2 hw
      · exact fieldsOK2_of_gen hf (fixWs2_w1 (by omega))
          (fun hk => fixWs2_w3 (genKey3_words hk) (by have := genKey3_words hk; omega))
    · simp only [hh, ite_false] at hent
      have hsp := hwf.span h ent hent
      have hwd' := Node.units_pos ent.node
      simp only [Handle] at hsp
      obtain ⟨hH, hF⟩ := har.node h ent hent
      refine ⟨?_, ?_⟩
      · unfold hdrAt at hH ⊢
        rw [fixWs2_old (by omega), hres h]
        simpa [hh] using hH
      · exact fieldsOK2_of_eq (fun m hm => fixWs2_old (by omega)) hF
  · intro h ent hent
    rw [nodes_insert2 hst'] at hent
    by_cases hh : h = placeU st.top v
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      refine FvrW.of_kidsOK hwf.toWF hk (fun m hm => fixWs2_old (by omega)) ?_ hfvr
      unfold hdrAt
      rw [fixWs2_hdr (by omega), fld_low2 w 11 1 (by omega)]
    · simp only [hh, ite_false] at hent
      exact har.fvr_old hwf.toWF (fun m hm => fixWs2_old (by omega)) hent

/-- A live T_GEN node lies in units `[2, top)`, `2 * words` of them. -/
theorem gen_span_units2 (hwf : st.WF2) {g : Handle} {v : Node} (hv : st.node? g = some v) (hin : inGen v = true) :
    2 ≤ g ∧ g + 2 * v.words ≤ st.top := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have h := hwf.span g ent hent
  rw [gen_units2 hin] at h
  exact h

/-- **`PayloadOK2` after the miss path**. -/
theorem PayloadOK2.insert_fix {us : List (BitVec 32)} (hwf : st.WF2) (hp : PayloadOK2 st us) {v : Node}
    (hf : genFixed v = true) {st' : Store}
    (hnode' : ∀ g, st'.node? g = if g = placeU st.top v then some v else st.node? g)
    (hlen : placeU st.top v + v.units ≤ us.length) {w : BitVec 64} (hnb : NatBitOK w v) :
    PayloadOK2 st' (fixWs2 us st.top v w) := by
  have hin : inGen v = true := by simp [inGen, hf]
  have hu := gen_units2 hin
  have hwd := genFixed_words hf
  have hpl := top_le_place st.top v
  have hold : ∀ m, m < st.top → (fixWs2 us st.top v w).getD m 0 = us.getD m 0 :=
    fun m hm => fixWs2_old hm
  have hold64 : ∀ j, j + 2 ≤ st.top → u64At (fixWs2 us st.top v w) j = u64At us j :=
    fun j hj => u64At_congr (fun m hm => hold m (by omega))
  have hvr := gen_genFixed_genVar hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g v' hv' hf'
    rw [hnode'] at hv'
    by_cases hg : g = placeU st.top v
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      subst hg
      exact ⟨fixWs2_w1 (by omega),
        fun hk => fixWs2_w3 (genKey3_words hk) (by have := genKey3_words hk; omega)⟩
    · rw [ite_eq_right hg] at hv'
      obtain ⟨h1, h3⟩ := hp.fixW2 g v' hv' hf'
      have hs := gen_span_units2 hwf hv' (by simp [inGen, hf'])
      have h2 := gen_two_le_words v'
      simp only [Handle] at hs
      refine ⟨by rw [hold64 _ (by omega)]; exact h1, fun hk => ?_⟩
      have h4 := genKey3_words hk
      rw [hold64 _ (by omega)]
      exact h3 hk
  · intro g v' hv' hvv
    rw [hnode'] at hv'
    by_cases hg : g = placeU st.top v
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      rw [hvr] at hvv; cases hvv
    · rw [ite_eq_right hg] at hv'
      have hk := hp.key2 g v' hv' hvv
      have hs := gen_span_units2 hwf hv' (by simp [inGen, hvv])
      have hc := gen_chunk_span hvv
      simp only [Handle] at hs
      intro j hj
      rw [hold64 _ (by omega)]
      exact hk j hj
  · intro g n hv' hbig
    rw [hnode'] at hv'
    by_cases hg : g = placeU st.top v
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      simp only [genFixed, decide_eq_true_eq] at hf
      omega
    · rw [ite_eq_right hg] at hv'
      obtain ⟨h1, h3⟩ := hp.bigLink2 g n hv' hbig
      have hs := gen_span_units2 hwf hv' (gen_inGen_of_natLit n)
      have hw5 : (Node.e (.natLit n)).words = 5 + limbs n := by
        simp only [Node.words]
        have : ¬ n < 2 ^ 64 := by omega
        simp [this]
      rw [hw5] at hs
      simp only [Handle] at hs
      rw [hold64 _ (by omega), hold64 _ (by omega)]
      exact ⟨h1, h3⟩
  · intro g v' hv'
    rw [hnode'] at hv'
    by_cases hg : g = placeU st.top v
    · rw [ite_eq_left hg] at hv'
      obtain rfl := Option.some.inj hv'
      subst hg
      have e : hdrAt (fixWs2 us st.top v w) (placeU st.top v) = (w.extractLsb' 0 32).setWidth 64 := by
        unfold hdrAt; rw [fixWs2_hdr (by omega)]
      rw [e]
      exact NatBitOK.low2 hnb
    · rw [ite_eq_right hg] at hv'
      obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv'
      have hs := hwf.span g ent hent
      have hpos := Node.units_pos ent.node
      simp only [Handle] at hs
      have e : hdrAt (fixWs2 us st.top v w) g = hdrAt us g := by
        unfold hdrAt; rw [hold g (by omega)]
      rw [e]
      exact hp.natBit2 g _ hv'

theorem StoreImgOK2.miss_fix {img : StoreImg2} {t : GenImg} (hok : StoreImgOK2 st img) (hg : GenOKx st t)
    (hp : PayloadOK2 st img.us) {v : Node} (hfx : genFixed v = true) (hkids : st.KidsOK v) (hfit : v.fits = true)
    (habs : ∀ h, st.node? h ≠ some v) (hroom : placeU st.top v + v.units ≤ st.cap)
    {w : BitVec 64} (hw : HdrOK w v (hdrOf st v) (st.resOf v)) (hfvr : FvrW w img.us v) (hnb : NatBitOK w v)
    {d : Nat} (hd : d < t.n) (hz : t.slot (t.walk (t.home v) d) = 0#64)
    (hnz : ∀ e, e < d → t.slot (t.walk (t.home v) e) ≠ 0#64) (hlim : t.count < t.limit) :
    ∃ st', st.intern2 v = some (placeU st.top v, st') ∧ StoreImgOK2 st' (fixImg2 img v w) ∧
      GenOKx st' (t.put (t.walk (t.home v) d) (slotWord v (placeU st.top v))) ∧
      PayloadOK2 st' (fixImg2 img v w).us := by
  have hwf := hok.wf
  have hwf2 := hok.wf2
  have htopimg := hok.top
  have hcap := hwf.cap_le
  have hup := Node.units_pos v
  have hidx : st.index[v]? = none := by
    cases hi : st.index[v]? with
    | none => rfl
    | some h => exact absurd ((hwf.index _ _).mp hi) (habs h)
  obtain ⟨⟨h0, st'⟩, hi⟩ : ∃ p, st.intern2 v = some p := by
    cases hc : st.intern2 v with
    | none =>
      obtain ⟨-, h2⟩ := ConLecheX86.Link.intern2_none hc
      rw [hfit] at h2
      simp only [Bool.true_eq_false, false_or] at h2
      omega
    | some p => exact ⟨p, rfl⟩
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern2_spec_WF2 hwf2 hkids hi
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx', -⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hidx] at hidx'; cases hidx'
  have hnodes : (ConLecheX86.Link.addNode2 st v).nodes =
      st.nodes.insert (placeU st.top v) ⟨v, hdrOf st v⟩ := rfl
  have hnode' : ∀ g, (ConLecheX86.Link.addNode2 st v).node? g =
      if g = placeU st.top v then some v else st.node? g := by
    intro g
    rw [ConLecheX86.Link.addNode2_node?]
    by_cases hg : g = placeU st.top v
    · rw [ite_eq_left hg.symm, ite_eq_left hg]
    · rw [ite_eq_right (Ne.symm hg), ite_eq_right hg]
  have hres : ∀ g, (ConLecheX86.Link.addNode2 st v).resBit g =
      (if g = placeU st.top v then st.resOf v else st.resBit g) := by
    rcases ConLecheX86.Link.intern2_res hwf hi with he | ⟨-, hr⟩
    · exfalso
      have e := congrArg Store.top he
      simp only [ConLecheX86.Link.addNode2] at e
      have := top_le_place st.top v
      omega
    · exact hr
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
  obtain ⟨kA, kL, kP⟩ := keys_none_of_fixed hfx
  have hin : inGen v = true := by simp [inGen, hfx]
  refine ⟨_, hi, ?_, ?_, ?_⟩
  · refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ArenaOK2 _ (fixWs2 img.us img.top v w)
      rw [htopimg]
      exact ArenaOK2.insert_fix hwf2 hok.arena hfx hnodes rfl hroom hres hw hfvr hkids
    · show placeU img.top v + v.units = placeU st.top v + v.units
      rw [htopimg]
    · show img.limit = st.cap
      exact hok.limit
    · exact hok.tapp.add_other hold (hnew _ (ConLecheX86.Hand.Prove.Store.HomeRange.keyAppL_none kA))
    · exact hok.tlam.add_other hold (hnew keyLam kL)
    · exact hok.tpi.add_other hold (hnew keyPi kP)
    · refine BehindOK.add hwf2 hok.behind hnode' rfl (by rw [hok.arena.len]; exact hroom) (fixWs2_length _ _ _ _)
        (fun m hm => ?_) (fun hp => ?_)
      · exact fixWs2_old (by rw [htopimg]; exact hm)
      · show (fixWs2 img.us img.top v w).getD st.top 0 = 0
        rw [htopimg, fixWs2_pad hp (by have := hok.arena.len; have := hwf2.top_le; omega)]
  ·
    have hg' : GenOKx (st.padTop2 v) t :=
      ⟨hg.lg_pos, hg.lg_le, hg.len, hg.count, hg.limit, hg.limit_lt, hg.sound, hg.complete, hg.lg_ge3, hg.al8,
        hg.nowrap⟩
    exact GenOKx.put_fix hg' (hwf.padTop2 v (by omega)) hin hnode' (by show placeU st.top v < 2 ^ 32; omega) hd
      hz hnz hlim
  · show PayloadOK2 _ (fixWs2 img.us img.top v w)
    rw [htopimg]
    exact PayloadOK2.insert_fix hwf2 hp hfx hnode' (by rw [hok.arena.len]; exact hroom) hnb

end ConLecheX86.Prove.Store
