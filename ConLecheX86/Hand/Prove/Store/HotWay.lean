import ConLecheX86.Hand.Prove.Store.HotSeq

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotNear (nodup_len_le BehindEx)
open ConLecheX86.Hand.Prove.Store.HotSeq

namespace ConLecheX86.Hand.Prove.Store.HotWay

/-! ## A sequence of places -/

/-- What makes a sequence of places: the first place's number, the running product at the start, the factor. -/
structure Way where
  first : BitVec 64 → BitVec 64
  base : BitVec 64 → BitVec 64
  /-- The first place lies in as many places as this. -/
  facF : HotImg → Nat
  fac : HotImg → Nat
  facF_le : ∀ t : HotImg, t.limit < t.n → facF t ≤ t.n
  fac_le : ∀ t : HotImg, t.limit < t.n → fac t ≤ t.n
  facF_congr : ∀ t t' : HotImg, t'.limit = t.limit → t'.lg = t.lg → t'.near = t.near → facF t' = facF t
  fac_congr : ∀ t t' : HotImg, t'.limit = t.limit → t'.lg = t.lg → fac t' = fac t

namespace Way

/-- The number whose part of the range is the `i`-th place. -/
def placeKey (W : Way) (k : BitVec 64) (i : Nat) : BitVec 64 := if i = 0 then W.first k else powKey (W.base k) i

/-- The `i`-th place of a key. -/
def placeAt (W : Way) (t : HotImg) (k : BitVec 64) (i : Nat) : Nat := (W.placeKey k i).toNat * (if i = 0 then W.facF t else W.fac t) / 2 ^ 64

/-- The `n`-th slot of the path of `k`. -/
def seq (W : Way) (t : HotImg) (k : BitVec 64) (n : Nat) : Nat := t.walk (W.placeAt t k (placeOf n)) (n - 8 * placeOf n)

/-- T_LAM's and T_PI's. -/
def bin : Way where
  first k := HC * k
  base k := HC * k
  facF t := min t.near t.n
  fac t := t.n
  facF_le _ _ := Nat.min_le_right _ _
  fac_le _ _ := Nat.le_refl _
  facF_congr _ _ _ h hf := by unfold HotImg.n; rw [h, hf]
  fac_congr _ _ _ h := by unfold HotImg.n; rw [h]

variable (W : Way)

theorem seq_lt (t : HotImg) (k : BitVec 64) (n : Nat) : W.seq t k n < t.n := HotImg.walk_lt _ _ _

variable {W}

theorem placeAt_lt {t : HotImg} (hlim : t.limit < t.n) (k : BitVec 64) (i : Nat) : W.placeAt t k i < t.n := by
  unfold placeAt
  have hk := (W.placeKey k i).isLt
  have hf : (if i = 0 then W.facF t else W.fac t) ≤ t.n := by
    split
    · exact W.facF_le t hlim
    · exact W.fac_le t hlim
  refine Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hf) ?_)
  exact Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos _)

/-- The path reads the table's limit, its log and the first range alone. -/
theorem seq_congr {t t' : HotImg} (hl : t'.limit = t.limit) (hg : t'.lg = t.lg) (hf : t'.near = t.near) : W.seq t' = W.seq t := by
  funext k n
  unfold seq placeAt HotImg.walk HotImg.n
  rw [W.fac_congr t t' hl hg, W.facF_congr t t' hl hg hf, hg]

theorem seq_put (t : HotImg) (i h : Nat) : W.seq (t.put i h) = W.seq t := seq_congr rfl rfl rfl

theorem seq_zero {t : HotImg} (hlim : t.limit < t.n) (k : BitVec 64) : W.seq t k 0 = W.placeAt t k 0 := by
  show (W.placeAt t k 0 + 0) % t.n = _
  rw [Nat.add_zero, Nat.mod_eq_of_lt (placeAt_lt hlim k 0)]

/-- **One slot further**: but where a new place begins. -/
theorem seq_on (t : HotImg) (k : BitVec 64) {n : Nat} (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) :
    W.seq t k (n + 1) = (W.seq t k n + 1) % t.n := by
  have e : placeOf (n + 1) = placeOf n := by unfold placeOf; omega
  have e2 : n + 1 - 8 * placeOf n = (n - 8 * placeOf n) + 1 := by unfold placeOf; omega
  unfold seq
  rw [e, e2, HotImg.walk_succ]

/-- **The next place**: after 8 slots, 65 times. -/
theorem seq_far {t : HotImg} (hlim : t.limit < t.n) (k : BitVec 64) {n : Nat} (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    W.seq t k (n + 1) = W.placeAt t k (placeOf n + 1) := by
  have e : placeOf (n + 1) = placeOf n + 1 := by unfold placeOf; omega
  have e2 : n + 1 - 8 * (placeOf n + 1) = 0 := by unfold placeOf; omega
  unfold seq
  rw [e, e2]
  show (W.placeAt t k (placeOf n + 1) + 0) % t.n = _
  rw [Nat.add_zero, Nat.mod_eq_of_lt (placeAt_lt hlim k _)]

/-- Behind the last place the path goes round the table. -/
theorem seq_ring (t : HotImg) (k : BitVec 64) (d : Nat) : W.seq t k (520 + d) = t.walk (W.placeAt t k 65) d := by
  have e : placeOf (520 + d) = 65 := by unfold placeOf; omega
  have e2 : 520 + d - 8 * 65 = d := by omega
  unfold seq
  rw [e, e2]

end Way

/-! ## The table's law -/

variable {W : Way} {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st st' : Store} {t : HotImg}

/-- The handle `h` is on the path of `k`, and every slot before it is occupied. -/
def OnSeq (W : Way) (t : HotImg) (k : BitVec 64) (h : Nat) : Prop := ∃ d, t.slot (W.seq t k d) = h ∧ ∀ e, e < d → t.slot (W.seq t k e) ≠ 0

/-- `HotOKx` over the fixed sequence of places: every occupied slot names a live node of the kind; every such node but those
with `Ex t h v` is on the path of its key; an empty slot exists. The log is at most 31: the walker's count of 32 bits does
not come round (`seqLen_lt`). -/
structure HotOKw (W : Way) (keyOf : Node → Option (BitVec 64)) (Ex : HotImg → Nat → Node → Prop) (st : Store) (t : HotImg) :
    Prop where
  lg_pos : 1 ≤ t.lg
  lg_le31 : t.lg ≤ 31
  len : t.slots.length = t.n
  occ : t.occ ≤ t.count
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  sound : ∀ i, i < t.n → t.slot i ≠ 0 → ∃ v, st.node? (t.slot i) = some v ∧ (keyOf v).isSome
  complete : ∀ (h : Handle) (v : Node) (k : BitVec 64), st.node? h = some v → keyOf v = some k →
    Ex t h v ∨ OnSeq W t k h
  /-- The first home lies in the table. -/
  near_le : t.near ≤ t.n

theorem HotOKw.lg_le (ht : HotOKw W keyOf Ex st t) : t.lg ≤ 56 := Nat.le_trans ht.lg_le31 (by decide)

theorem HotOKw.n_le (ht : HotOKw W keyOf Ex st t) : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) ht.lg_le31

/-- The walker's count does not come round. -/
theorem HotOKw.seqLen_lt (ht : HotOKw W keyOf Ex st t) : seqLen t < 2 ^ 32 := by
  have := ht.n_le
  unfold seqLen
  omega

/-- The law of the slots from one home on, without its last field, and the bound: what an empty table of the layout and a
table that the flush has cleared are given by. -/
theorem HotOKw.of_empty {keyOf' : Node → Option (BitVec 64)} {Ex' : HotImg → Nat → Node → Prop} (ht : HotNear.HotOKx keyOf' Ex' st t)
    (h31 : t.lg ≤ 31) (hf : t.near ≤ t.n) (h0 : ∀ i, i < t.n → t.slot i = 0)
    (hno : ∀ h : Handle, st.node? h = none) : HotOKw W keyOf Ex st t :=
  ⟨ht.lg_pos, h31, ht.len, ht.occ, ht.limit, ht.limit_lt, fun i hi hs => absurd (h0 i hi) hs,
    fun h v k hv _ => (by rw [hno h] at hv; cases hv), hf⟩

/-- An empty slot exists. -/
theorem HotOKw.exists_zero (ht : HotOKw W keyOf Ex st t) : ∃ i, i < t.n ∧ t.slot i = 0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i, i < t.n → (t.slot i != 0) = true := by
    intro i hi
    have : t.slot i ≠ 0 := fun h0 => hno ⟨i, hi, h0⟩
    simpa using this
  have hocc : t.occ = t.n := filter_range_all hall
  have h1 := ht.occ
  have h2 := ht.limit
  have h3 := ht.limit_lt
  omega

/-- **The end of the loop**: every path meets an empty slot within `seqLen t` steps. -/
theorem HotOKw.exists_empty (ht : HotOKw W keyOf Ex st t) (k : BitVec 64) : ∃ de, de < seqLen t ∧ t.slot (W.seq t k de) = 0 := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  obtain ⟨i, hi, hk⟩ := ht.exists_zero
  let x := W.placeAt t k 65
  refine ⟨520 + (i + t.n - x % t.n) % t.n, ?_, ?_⟩
  · have := Nat.mod_lt (i + t.n - x % t.n) hn
    unfold seqLen
    omega
  rw [Way.seq_ring]
  show t.slot ((x + (i + t.n - x % t.n) % t.n) % t.n) = 0
  rw [Nat.add_mod_mod]
  have e : x + (i + t.n - x % t.n) = i + t.n * (x / t.n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod x t.n
    have := Nat.mod_lt x hn
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  exact hk

/-- If the first `d + 1` slots of a path are occupied, there is one more to look at. -/
theorem HotOKw.next_lt (ht : HotOKw W keyOf Ex st t) {k : BitVec 64} {d : Nat} (hb : ∀ e, e < d + 1 → t.slot (W.seq t k e) ≠ 0) :
    d + 1 < seqLen t := by
  refine Nat.lt_of_not_le fun hc => ?_
  obtain ⟨de, hde, hz⟩ := ht.exists_empty k
  exact hb de (by omega) hz

/-- **Room for all others**: the live nodes of the kind that are not in their second place are no more than the limit. -/
theorem HotOKw.others_le (hwf : st.WF) (ht : HotOKw W keyOf Ex st t) {hs : List Handle} (hnd : hs.Nodup)
    (hin : ∀ h ∈ hs, ∃ v k, st.node? h = some v ∧ keyOf v = some k ∧ ¬ Ex t h v) : hs.length ≤ t.limit := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  have hsub : hs ⊆ ((List.range t.n).filter (fun i => t.slot i != 0)).map t.slot := by
    intro h hh
    obtain ⟨v, k, hv, hk, hx⟩ := hin h hh
    obtain ⟨d, hsl, -⟩ := (ht.complete h v k hv hk).resolve_left hx
    have h1 : h ≠ 0 := by
      have hb := handle_bounds hwf hv
      simp only [Handle] at hb ⊢
      omega
    refine List.mem_map.mpr ⟨W.seq t k d,
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩, hsl⟩
    show (t.slot (W.seq t k d) != 0) = true
    rw [hsl]
    exact bne_iff_ne.mpr h1
  have hle := nodup_len_le hnd hsub
  rw [List.length_map] at hle
  exact Nat.le_trans hle (Nat.le_trans ht.occ ht.limit)

/-- **A new node is entered**: the empty slot `j` gets the handle `st.top` of the new node `v`. The slot is one of its
second places, or the end of its path. The nodes in a second place stay there. -/
theorem HotOKw.put (hwf : st.WF) (ht : HotOKw W keyOf Ex st t) {v : Node} {k : BitVec 64} (hk : keyOf v = some k)
    (hnode' : ∀ g : Handle, st'.node? g = if (g : Nat) = st.top then some v else st.node? g)
    (htop : st.top < 2 ^ 32) {j : Nat} (hj : j < t.n) (hz : t.slot j = 0) (hlim : t.count < t.limit)
    (hplace : Ex (t.put j st.top) st.top v ∨
      ∃ d0, W.seq t k d0 = j ∧ ∀ e, e < d0 → t.slot (W.seq t k e) ≠ 0)
    (hkeepX : ∀ (g : Handle) (w : Node), st.node? g = some w → Ex t g w → Ex (t.put j st.top) g w) :
    HotOKw W keyOf Ex st' (t.put j st.top) := by
  have hlen := ht.len
  have hjl : j < t.slots.length := by rw [hlen]; exact hj
  have htop1 := hwf.top_pos
  have hself : (t.put j st.top).slot j = st.top := t.put_slot_self hjl htop
  have hkeep : ∀ m, t.slot m ≠ 0 → (t.put j st.top).slot m ≠ 0 := by
    intro m hm
    by_cases hmj : m = j
    · subst hmj; rw [hself]; omega
    · rw [t.put_slot_ne hmj]; exact hm
  refine ⟨ht.lg_pos, ht.lg_le31, ?_, ?_, ?_, ht.limit_lt, ?_, ?_, ht.near_le⟩
  · show (t.slots.set j _).length = t.n
    rw [List.length_set]; exact hlen
  · show ((List.range t.n).filter (fun i => (t.put j st.top).slot i != 0)).length ≤ t.count + 1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_right ht.occ 1)
    apply filter_range_update (j := j)
    · simp [hz]
    · simp only [hself, bne_iff_ne, ne_eq]; omega
    · intro i hij
      rw [t.put_slot_ne hij]
    · exact hj
  · show t.count + 1 ≤ t.limit
    omega
  · intro i hi hs
    by_cases hij : i = j
    · subst hij
      rw [hself]
      refine ⟨v, ?_, by rw [hk]; rfl⟩
      rw [hnode', ite_eq_left rfl]
    · rw [t.put_slot_ne hij] at hs ⊢
      obtain ⟨w, hw, hkw⟩ := ht.sound i hi hs
      refine ⟨w, ?_, hkw⟩
      obtain ⟨ent, hent, -⟩ := node?_eq_some hw
      rw [hnode', ite_eq_right (Nat.ne_of_lt (lt_top_of_nodes hwf hent))]
      exact hw
  · intro g w k' hw hkw
    rw [hnode'] at hw
    by_cases hg : (g : Nat) = st.top
    · rw [ite_eq_left hg] at hw
      obtain rfl := Option.some.inj hw
      have hk' : k = k' := by rw [hk] at hkw; exact Option.some.inj hkw
      subst hk'
      rcases hplace with hx | ⟨d0, hjd, hnz⟩
      · left
        rw [show (g : Nat) = st.top from hg]
        exact hx
      · right
        refine ⟨d0, ?_, ?_⟩
        · rw [Way.seq_put, hjd, hself]
          exact hg.symm
        · intro e he
          rw [Way.seq_put]
          exact hkeep _ (hnz e he)
    · rw [ite_eq_right hg] at hw
      rcases ht.complete g w k' hw hkw with hx | ⟨d, hsl, hpre⟩
      · exact Or.inl (hkeepX g w hw hx)
      · right
        have hb := handle_bounds hwf hw
        simp only [Handle] at hb hsl
        have hne : W.seq t k' d ≠ j := by
          intro e
          rw [e, hz] at hsl
          omega
        refine ⟨d, ?_, ?_⟩
        · rw [Way.seq_put, t.put_slot_ne hne]; exact hsl
        · intro e he
          rw [Way.seq_put]
          exact hkeep _ (hpre e he)

/-- **A new node in its second place, not entered**: the table and its count stay. -/
theorem HotOKw.add_place (hwf : st.WF) (ht : HotOKw W keyOf Ex st t) {v : Node}
    (hnode' : ∀ g : Handle, st'.node? g = if (g : Nat) = st.top then some v else st.node? g)
    (hplace : Ex t st.top v) : HotOKw W keyOf Ex st' t := by
  refine ⟨ht.lg_pos, ht.lg_le31, ht.len, ht.occ, ht.limit, ht.limit_lt, ?_, ?_, ht.near_le⟩
  · intro i hi hs
    obtain ⟨w, hw, hkw⟩ := ht.sound i hi hs
    refine ⟨w, ?_, hkw⟩
    obtain ⟨ent, hent, -⟩ := node?_eq_some hw
    show st'.node? (t.slot i) = some w
    rw [hnode', ite_eq_right (Nat.ne_of_lt (lt_top_of_nodes hwf hent))]
    exact hw
  · intro g w k hw hk
    rw [hnode'] at hw
    by_cases hg : (g : Nat) = st.top
    · rw [ite_eq_left hg] at hw
      obtain rfl := Option.some.inj hw
      left
      rw [show (g : Nat) = st.top from hg]
      exact hplace
    · rw [ite_eq_right hg] at hw
      exact ht.complete g w k hw hk

/-- **The same nodes**: a store with the same nodes, whatever else it changed. -/
theorem HotOKw.congr (ht : HotOKw W keyOf Ex st t) (he : ∀ g : Handle, st'.node? g = st.node? g) : HotOKw W keyOf Ex st' t :=
  ⟨ht.lg_pos, ht.lg_le31, ht.len, ht.occ,
    ht.limit, ht.limit_lt,
    fun i hi hs => by obtain ⟨v, hv, hk⟩ := ht.sound i hi hs; exact ⟨v, (he _).trans hv, hk⟩,
    fun h v k hv hk => ht.complete h v k ((he h).symm.trans hv) hk, ht.near_le⟩

/-- **Nodes of another kind are added**: the table and its count stay. -/
theorem HotOKw.add_other (ht : HotOKw W keyOf Ex st t)
    (hold : ∀ h v, st.node? h = some v → st'.node? h = some v)
    (hnew : ∀ h v, st'.node? h = some v → st.node? h = some v ∨ keyOf v = none) : HotOKw W keyOf Ex st' t := by
  refine ⟨ht.lg_pos, ht.lg_le31, ht.len, ht.occ, ht.limit, ht.limit_lt, ?_, ?_, ht.near_le⟩
  · intro i hi hs
    obtain ⟨v, hv, hk⟩ := ht.sound i hi hs
    exact ⟨v, hold _ _ hv, hk⟩
  · intro h v k hv hk
    rcases hnew h v hv with hv' | hn
    · exact ht.complete h v k hv' hk
    · rw [hn] at hk; exact absurd hk (by simp)

/-! ## The two second places -/

/-- **One node more, not entered**: the stores agree but at `i`, where the old one has none and the new one a node of another
kind, or one that stands at its second place. -/
theorem HotOKw.grow {place : Node → Nat} {A B : Store} {i : Nat} (h : HotOKw W keyOf (BehindEx place) A t)
    (he : ∀ g : Handle, (g : Nat) ≠ i → B.node? g = A.node? g) (hA : A.node? i = none)
    (hk : ∀ v, B.node? i = some v → keyOf v = none ∨ i = place v) : HotOKw W keyOf (BehindEx place) B t := by
  refine ⟨h.lg_pos, h.lg_le31, h.len, h.occ, h.limit, h.limit_lt, ?_, ?_, h.near_le⟩
  · intro j hj hne
    obtain ⟨v, hv, hks⟩ := h.sound j hj hne
    refine ⟨v, ?_, hks⟩
    by_cases hi : t.slot j = i
    · rw [hi, hA] at hv
      exact absurd hv (by simp)
    · rw [he (t.slot j) hi]
      exact hv
  · intro g v k hv hks
    by_cases hi : (g : Nat) = i
    · have hg : g = i := hi
      rw [hg] at hv ⊢
      rcases hk v hv with h0 | h0
      · rw [h0] at hks; exact absurd hks (by simp)
      · exact Or.inl h0
    · rw [he g hi] at hv
      exact h.complete g v k hv hks

/-- The first look, `imulq; mulq` by the first range. -/
theorem HotOKw.first_step (ht : HotOKw W keyOf Ex st t) (k : BitVec 64) :
    (BitVec.ofInt 64 ((BitVec.unsigned (W.first k) * (BitVec.ofNat 64 (W.facF t)).unsigned) >>> 64)).toNat = W.seq t k 0 := by
  have h1 := W.facF_le t ht.limit_lt
  have h2 := ht.n_le
  rw [mul_hi_toNat _ (by omega), W.seq_zero ht.limit_lt]
  rfl

/-- T_LAM's and T_PI's first look: the range as its cell holds it. -/
theorem HotOKw.first_bin (ht : HotOKw .bin keyOf Ex st t) (k : BitVec 64) :
    (BitVec.ofInt 64 ((BitVec.unsigned (HC * k) * (BitVec.ofNat 64 t.near).unsigned) >>> 64)).toNat = Way.bin.seq t k 0 := by
  have h := ht.first_step k
  rw [show Way.bin.facF t = t.near from Nat.min_eq_left ht.near_le] at h
  exact h

/-- **One slot further**, by number: `addq $1; andq` the capacity less one. -/
theorem HotOKw.on_step (ht : HotOKw W keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r.toNat = W.seq t k n)
    (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) : ((r + 1#64) &&& BitVec.ofNat 64 (t.n - 1)).toNat = W.seq t k (n + 1) := by
  have hi := W.seq_lt t k n
  have hp := ht.n_le
  rw [W.seq_on t k hn]
  generalize W.seq t k n = i at hr hi ⊢
  have hn2 : t.n = 2 ^ t.lg := rfl
  rw [BitVec.toNat_and, BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : t.n - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64), hn2, Nat.and_two_pow_sub_one_eq_mod]

/-- **One slot further**, by bytes: `addq $4; andq` the mask by bytes. -/
theorem HotOKw.on_step4 (ht : HotOKw W keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r.toNat = 4 * W.seq t k n)
    (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) :
    ((r + 4#64) &&& BitVec.ofNat 64 ((t.n - 1) * 4)).toNat = 4 * W.seq t k (n + 1) := by
  rw [wrap_toNat t hr (W.seq_lt t k n) ht.lg_le, W.seq_on t k hn]

/-- **The next place**: `imulq HC` on the running product, `mulq` by the factor. -/
theorem HotOKw.far_step (ht : HotOKw W keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r = runKey (W.base k) (n + 1))
    (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    (BitVec.ofInt 64 ((BitVec.unsigned r * (BitVec.ofNat 64 (W.fac t)).unsigned) >>> 64)).toNat = W.seq t k (n + 1) := by
  have h1 := W.fac_le t ht.limit_lt
  have h2 := ht.n_le
  have e : placeOf (n + 1) = placeOf n + 1 := by unfold placeOf; omega
  rw [mul_hi_toNat _ (by omega), W.seq_far ht.limit_lt k h16 hn, hr]
  unfold Way.placeAt Way.placeKey runKey
  rw [e, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _)]

/-- The slot by bytes, `leaq 0(,%rdx,4)`. -/
theorem HotOKw.bytes_step (ht : HotOKw W keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r.toNat = W.seq t k n) :
    (r * 4#64).toNat = 4 * W.seq t k n := by
  have hi := W.seq_lt t k n
  have hp := ht.n_le
  rw [BitVec.toNat_mul, hr]
  simp only [BitVec.toNat_ofNat]
  omega

end ConLecheX86.Hand.Prove.Store.HotWay
