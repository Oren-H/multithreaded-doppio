import ConLecheX86.Hand.Prove.Store.HotNear
import X86WP.Rules.Int2
import ConLecheX86.Prove.Store.Bits

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotNear (nodup_len_le BehindEx)

namespace ConLecheX86.Hand.Prove.Store.HotSeq

/-! ## The path -/

/-- The multiplier of the ordered place: `5 * 2^32 + 4`, so that `k = f + a * 2^32` goes to `5 f + 4 a`, scaled into the range. -/
def HCO : BitVec 64 := 21474836484#64

/-- The key times the `i`-th power of `HC`. -/
def powKey (k : BitVec 64) : Nat → BitVec 64
  | 0 => k
  | i + 1 => HC * powKey k i

/-- The number whose part of the range is the `i`-th place. -/
def placeKey (k : BitVec 64) (i : Nat) : BitVec 64 := if i = 0 then HCO * k else powKey k i

/-- How many slots the `i`-th place may lie in: the places 1 to 3 in the first `near`, the others below the limit. -/
def range (t : HotImg) (i : Nat) : Nat := if i = 0 then t.limit else if i ≤ 3 then min t.near t.limit else t.limit

/-- The `i`-th place of a key: a slot below the table's limit. -/
def placeAt (t : HotImg) (k : BitVec 64) (i : Nat) : Nat := (placeKey k i).toNat * range t i / 2 ^ 64

/-- Which place the `n`-th slot of a path belongs to: 8 slots each, the last one without end. -/
def placeOf (n : Nat) : Nat := min (n / 8) 65

/-- The same with 4 slots each: T_APP. -/
def placeOf4 (n : Nat) : Nat := min (n / 4) 65

/-- The `n`-th slot of the path of `k`. -/
def slotSeq (t : HotImg) (k : BitVec 64) (n : Nat) : Nat := t.walk (placeAt t k (placeOf4 n)) (n - 4 * placeOf4 n)

/-- No path with 8 slots a place is longer before it meets an empty slot. -/
def seqLen (t : HotImg) : Nat := 520 + t.n

/-- No path of T_APP is longer before it meets an empty slot (`HotOKs.exists_empty`). -/
def seqLen4 (t : HotImg) : Nat := 260 + t.n

theorem slotSeq_lt (t : HotImg) (k : BitVec 64) (n : Nat) : slotSeq t k n < t.n := HotImg.walk_lt _ _ _

theorem range_le (t : HotImg) (i : Nat) : range t i ≤ t.limit := by
  unfold range
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.min_le_right _ _
    · exact Nat.le_refl _

theorem placeAt_lt {t : HotImg} (hlim : t.limit < t.n) (k : BitVec 64) (i : Nat) : placeAt t k i < t.n := by
  unfold placeAt
  have hk := (placeKey k i).isLt
  refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) hlim
  exact Nat.mul_le_mul (Nat.le_of_lt hk) (range_le t i)

theorem slotSeq_put (t : HotImg) (i h : Nat) : slotSeq (t.put i h) = slotSeq t := rfl

theorem slotSeq_zero {t : HotImg} (hlim : t.limit < t.n) (k : BitVec 64) : slotSeq t k 0 = placeAt t k 0 := by
  show (placeAt t k 0 + 0) % t.n = _
  rw [Nat.add_zero, Nat.mod_eq_of_lt (placeAt_lt hlim k 0)]

/-- **One slot further**: but where a new place begins. -/
theorem slotSeq_on (t : HotImg) (k : BitVec 64) {n : Nat} (hn : (n + 1) % 4 ≠ 0 ∨ 264 ≤ n + 1) :
    slotSeq t k (n + 1) = (slotSeq t k n + 1) % t.n := by
  have e : placeOf4 (n + 1) = placeOf4 n := by unfold placeOf4; omega
  have e2 : n + 1 - 4 * placeOf4 n = (n - 4 * placeOf4 n) + 1 := by unfold placeOf4; omega
  unfold slotSeq
  rw [e, e2, HotImg.walk_succ]

/-- **The next place**: after 4 slots, 65 times. -/
theorem slotSeq_far {t : HotImg} (hlim : t.limit < t.n) (k : BitVec 64) {n : Nat} (h4 : (n + 1) % 4 = 0) (hn : n + 1 < 264) :
    slotSeq t k (n + 1) = placeAt t k (placeOf4 n + 1) := by
  have e : placeOf4 (n + 1) = placeOf4 n + 1 := by unfold placeOf4; omega
  have e2 : n + 1 - 4 * (placeOf4 n + 1) = 0 := by unfold placeOf4; omega
  unfold slotSeq
  rw [e, e2]
  show (placeAt t k (placeOf4 n + 1) + 0) % t.n = _
  rw [Nat.add_zero, Nat.mod_eq_of_lt (placeAt_lt hlim k _)]

/-- Behind the last place the path goes round the table. -/
theorem slotSeq_ring (t : HotImg) (k : BitVec 64) (d : Nat) : slotSeq t k (260 + d) = t.walk (placeAt t k 65) d := by
  have e : placeOf4 (260 + d) = 65 := by unfold placeOf4; omega
  have e2 : 260 + d - 4 * 65 = d := by omega
  unfold slotSeq
  rw [e, e2]

/-! ## The walker's registers -/

/-- `ecx` after `n` steps. -/
def left (n : Nat) : BitVec 32 := 520#32 - BitVec.ofNat 32 n

/-- `r11` after `n` steps. -/
def runKey (k : BitVec 64) (n : Nat) : BitVec 64 := powKey k (placeOf n)

theorem left_zero : left 0 = 520#32 := by decide

/-- `subl $1, %ecx`. -/
theorem left_succ (n : Nat) : left n - 1#32 = left (n + 1) := by
  unfold left
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem left_lo {n : Nat} (hn : n ≤ 520) : (left n).toNat = 520 - n := by
  unfold left
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem left_hi {n : Nat} (hn : 520 < n) (h32 : n < 2 ^ 32) : (left n).toNat = 2 ^ 32 + 520 - n := by
  unfold left
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem left_mod (n : Nat) : (left n).toNat % 8 = (8 - n % 8) % 8 := by
  unfold left
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `testb $7, %cl`: zero where a place ends. -/
theorem left_low4 (n : Nat) : BitVec.setWidth 8 (left n) &&& 7#8 = 0#8 ↔ n % 8 = 0 := by
  have h := left_mod n
  have e : (BitVec.setWidth 8 (left n) &&& 7#8).toNat = (left n).toNat % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (7#8).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  constructor
  · intro h0
    rw [h0] at e
    have : (0#8).toNat = 0 := rfl
    omega
  · intro h0
    apply BitVec.eq_of_toNat_eq
    rw [e]
    show _ = 0
    omega

/-- `cmpl $512, %ecx; ja` where a place ends: above, the places are used up. -/
theorem left_above {n : Nat} (h16 : n % 8 = 0) (h0 : 0 < n) (h32 : n < 2 ^ 32) : 512 < (left n).toNat ↔ 528 ≤ n := by
  rcases Nat.lt_or_ge 520 n with h | h
  · rw [left_hi h h32]
    omega
  · rw [left_lo h]
    omega

/-- `imulq HC, %r11` where a new place begins. -/
theorem runKey_far (k : BitVec 64) {n : Nat} (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    HC * runKey k n = runKey k (n + 1) := by
  have e : placeOf (n + 1) = placeOf n + 1 := by unfold placeOf; omega
  unfold runKey
  rw [e]
  rfl

theorem runKey_on (k : BitVec 64) {n : Nat} (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) : runKey k (n + 1) = runKey k n := by
  have e : placeOf (n + 1) = placeOf n := by unfold placeOf; omega
  unfold runKey
  rw [e]

/-! ### The same with 4 slots a place -/

/-- T_APP's `ecx` after `n` steps. -/
def left4 (n : Nat) : BitVec 32 := 260#32 - BitVec.ofNat 32 n

/-- T_APP's `r11` after `n` steps. -/
def runKey4 (k : BitVec 64) (n : Nat) : BitVec 64 := powKey k (placeOf4 n)

theorem left4_zero : left4 0 = 260#32 := by decide

/-- `subl $1, %ecx`. -/
theorem left4_succ (n : Nat) : left4 n - 1#32 = left4 (n + 1) := by
  unfold left4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem left4_lo {n : Nat} (hn : n ≤ 260) : (left4 n).toNat = 260 - n := by
  unfold left4
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem left4_hi {n : Nat} (hn : 260 < n) (h32 : n < 2 ^ 32) : (left4 n).toNat = 2 ^ 32 + 260 - n := by
  unfold left4
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem left4_mod (n : Nat) : (left4 n).toNat % 4 = (4 - n % 4) % 4 := by
  unfold left4
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `testb $3, %cl`: zero where a place ends. -/
theorem left4_low2 (n : Nat) : BitVec.setWidth 8 (left4 n) &&& 3#8 = 0#8 ↔ n % 4 = 0 := by
  have h := left4_mod n
  have e : (BitVec.setWidth 8 (left4 n) &&& 3#8).toNat = (left4 n).toNat % 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (3#8).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  constructor
  · intro h0
    rw [h0] at e
    have : (0#8).toNat = 0 := rfl
    omega
  · intro h0
    apply BitVec.eq_of_toNat_eq
    rw [e]
    show _ = 0
    omega

/-- `cmpl $256, %ecx; ja` where a place ends: above, the places are used up. -/
theorem left4_above {n : Nat} (h4 : n % 4 = 0) (h0 : 0 < n) (h32 : n < 2 ^ 32) : 256 < (left4 n).toNat ↔ 264 ≤ n := by
  rcases Nat.lt_or_ge 260 n with h | h
  · rw [left4_hi h h32]
    omega
  · rw [left4_lo h]
    omega

/-- `cmpl $248, %ecx; jb` where a new place begins: below, the place is none of the near ones. -/
theorem left4_near {n : Nat} (hn : n < 264) (h4 : n % 4 = 0) : (left4 n).toNat < 248 ↔ 12 < n := by
  rw [left4_lo (by omega)]
  omega

/-- `imulq HC, %r11` where a new place begins. -/
theorem runKey4_far (k : BitVec 64) {n : Nat} (h4 : (n + 1) % 4 = 0) (hn : n + 1 < 264) :
    HC * runKey4 k n = runKey4 k (n + 1) := by
  have e : placeOf4 (n + 1) = placeOf4 n + 1 := by unfold placeOf4; omega
  unfold runKey4
  rw [e]
  rfl

theorem runKey4_on (k : BitVec 64) {n : Nat} (hn : (n + 1) % 4 ≠ 0 ∨ 264 ≤ n + 1) : runKey4 k (n + 1) = runKey4 k n := by
  have e : placeOf4 (n + 1) = placeOf4 n := by unfold placeOf4; omega
  unfold runKey4
  rw [e]

/-- `mulq S_TAPP_CAP`: the high half of a number times the limit. -/
theorem mul_hi_toNat (w : BitVec 64) {l : Nat} (hl : l < 2 ^ 64) :
    (BitVec.ofInt 64 ((BitVec.unsigned w * (BitVec.ofNat 64 l).unsigned) >>> 64)).toNat = w.toNat * l / 2 ^ 64 := by
  rw [X86WP.mul_hi_eq]
  have hw := w.isLt
  have hlt : w.toNat * l / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact Nat.mul_lt_mul_of_lt_of_le hw (Nat.le_of_lt hl) (Nat.two_pow_pos _)
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hl]
  omega

/-! ## The table's law -/

variable {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st st' : Store} {t : HotImg}

/-- The handle `h` is on the path of `k`, and every slot before it is occupied. -/
def OnSeq (t : HotImg) (k : BitVec 64) (h : Nat) : Prop := ∃ d, t.slot (slotSeq t k d) = h ∧ ∀ e, e < d → t.slot (slotSeq t k e) ≠ 0

/-- `HotOKx` over the fixed sequence of places: every occupied slot names a live node of the kind; every such node but those
with `Ex t h v` is on the path of its key; an empty slot exists. The log is at most 31: the walker's count of 32 bits does
not come round (`seqLen_lt`). -/
structure HotOKs (keyOf : Node → Option (BitVec 64)) (Ex : HotImg → Nat → Node → Prop) (st : Store) (t : HotImg) :
    Prop where
  lg_pos : 1 ≤ t.lg
  lg_le31 : t.lg ≤ 31
  len : t.slots.length = t.n
  occ : t.occ ≤ t.count
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  sound : ∀ i, i < t.n → t.slot i ≠ 0 → ∃ v, st.node? (t.slot i) = some v ∧ (keyOf v).isSome
  complete : ∀ (h : Handle) (v : Node) (k : BitVec 64), st.node? h = some v → keyOf v = some k →
    Ex t h v ∨ OnSeq t k h
  /-- The places 1 to 3 lie below the limit. -/
  near_le : t.near ≤ t.limit

theorem HotOKs.lg_le (ht : HotOKs keyOf Ex st t) : t.lg ≤ 56 := Nat.le_trans ht.lg_le31 (by decide)

theorem HotOKs.n_le (ht : HotOKs keyOf Ex st t) : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) ht.lg_le31

/-- The walker's count does not come round. -/
theorem HotOKs.seqLen_lt (ht : HotOKs keyOf Ex st t) : seqLen4 t < 2 ^ 32 := by
  have := ht.n_le
  unfold seqLen4
  omega

/-- The law of the slots from one home on, without its last field, and the bound: what an empty table of the layout and a
table that the flush has cleared are given by. -/
theorem HotOKs.of_empty {keyOf' : Node → Option (BitVec 64)} {Ex' : HotImg → Nat → Node → Prop} (ht : HotNear.HotOKx keyOf' Ex' st t)
    (h31 : t.lg ≤ 31) (hn : t.near ≤ t.limit) (h0 : ∀ i, i < t.n → t.slot i = 0)
    (hno : ∀ h : Handle, st.node? h = none) : HotOKs keyOf Ex st t :=
  ⟨ht.lg_pos, h31, ht.len, ht.occ, ht.limit, ht.limit_lt, fun i hi hs => absurd (h0 i hi) hs,
    fun h v k hv _ => (by rw [hno h] at hv; cases hv), hn⟩

/-- An empty slot exists. -/
theorem HotOKs.exists_zero (ht : HotOKs keyOf Ex st t) : ∃ i, i < t.n ∧ t.slot i = 0 := by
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

/-- **The end of the loop**: every path meets an empty slot within `seqLen4 t` steps. -/
theorem HotOKs.exists_empty (ht : HotOKs keyOf Ex st t) (k : BitVec 64) : ∃ de, de < seqLen4 t ∧ t.slot (slotSeq t k de) = 0 := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  obtain ⟨i, hi, hk⟩ := ht.exists_zero
  let x := placeAt t k 65
  refine ⟨260 + (i + t.n - x % t.n) % t.n, ?_, ?_⟩
  · have := Nat.mod_lt (i + t.n - x % t.n) hn
    unfold seqLen4
    omega
  rw [slotSeq_ring]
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
theorem HotOKs.next_lt (ht : HotOKs keyOf Ex st t) {k : BitVec 64} {d : Nat} (hb : ∀ e, e < d + 1 → t.slot (slotSeq t k e) ≠ 0) :
    d + 1 < seqLen4 t := by
  refine Nat.lt_of_not_le fun hc => ?_
  obtain ⟨de, hde, hz⟩ := ht.exists_empty k
  exact hb de (by omega) hz

/-- **Room for all others**: the live nodes of the kind that are not in their second place are no more than the limit. -/
theorem HotOKs.others_le (hwf : st.WF) (ht : HotOKs keyOf Ex st t) {hs : List Handle} (hnd : hs.Nodup)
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
    refine List.mem_map.mpr ⟨slotSeq t k d,
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩, hsl⟩
    show (t.slot (slotSeq t k d) != 0) = true
    rw [hsl]
    exact bne_iff_ne.mpr h1
  have hle := nodup_len_le hnd hsub
  rw [List.length_map] at hle
  exact Nat.le_trans hle (Nat.le_trans ht.occ ht.limit)

/-- **A new node is entered**: the empty slot `j` gets the handle `st.top` of the new node `v`. The slot is one of its
second places, or the end of its path. The nodes in a second place stay there. -/
theorem HotOKs.put (hwf : st.WF) (ht : HotOKs keyOf Ex st t) {v : Node} {k : BitVec 64} (hk : keyOf v = some k)
    (hnode' : ∀ g : Handle, st'.node? g = if (g : Nat) = st.top then some v else st.node? g)
    (htop : st.top < 2 ^ 32) {j : Nat} (hj : j < t.n) (hz : t.slot j = 0) (hlim : t.count < t.limit)
    (hplace : Ex (t.put j st.top) st.top v ∨
      ∃ d0, slotSeq t k d0 = j ∧ ∀ e, e < d0 → t.slot (slotSeq t k e) ≠ 0)
    (hkeepX : ∀ (g : Handle) (w : Node), st.node? g = some w → Ex t g w → Ex (t.put j st.top) g w) :
    HotOKs keyOf Ex st' (t.put j st.top) := by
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
        · rw [slotSeq_put, hjd, hself]
          exact hg.symm
        · intro e he
          rw [slotSeq_put]
          exact hkeep _ (hnz e he)
    · rw [ite_eq_right hg] at hw
      rcases ht.complete g w k' hw hkw with hx | ⟨d, hsl, hpre⟩
      · exact Or.inl (hkeepX g w hw hx)
      · right
        have hb := handle_bounds hwf hw
        simp only [Handle] at hb hsl
        have hne : slotSeq t k' d ≠ j := by
          intro e
          rw [e, hz] at hsl
          omega
        refine ⟨d, ?_, ?_⟩
        · rw [slotSeq_put, t.put_slot_ne hne]; exact hsl
        · intro e he
          rw [slotSeq_put]
          exact hkeep _ (hpre e he)

/-- **A new node in its second place, not entered**: the table and its count stay. -/
theorem HotOKs.add_place (hwf : st.WF) (ht : HotOKs keyOf Ex st t) {v : Node}
    (hnode' : ∀ g : Handle, st'.node? g = if (g : Nat) = st.top then some v else st.node? g)
    (hplace : Ex t st.top v) : HotOKs keyOf Ex st' t := by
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
theorem HotOKs.congr (ht : HotOKs keyOf Ex st t) (he : ∀ g : Handle, st'.node? g = st.node? g) : HotOKs keyOf Ex st' t :=
  ⟨ht.lg_pos, ht.lg_le31, ht.len, ht.occ,
    ht.limit, ht.limit_lt,
    fun i hi hs => by obtain ⟨v, hv, hk⟩ := ht.sound i hi hs; exact ⟨v, (he _).trans hv, hk⟩,
    fun h v k hv hk => ht.complete h v k ((he h).symm.trans hv) hk, ht.near_le⟩

/-- **Nodes of another kind are added**: the table and its count stay. -/
theorem HotOKs.add_other (ht : HotOKs keyOf Ex st t)
    (hold : ∀ h v, st.node? h = some v → st'.node? h = some v)
    (hnew : ∀ h v, st'.node? h = some v → st.node? h = some v ∨ keyOf v = none) : HotOKs keyOf Ex st' t := by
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
theorem HotOKs.grow {place : Node → Nat} {A B : Store} {i : Nat} (h : HotOKs keyOf (BehindEx place) A t)
    (he : ∀ g : Handle, (g : Nat) ≠ i → B.node? g = A.node? g) (hA : A.node? i = none)
    (hk : ∀ v, B.node? i = some v → keyOf v = none ∨ i = place v) : HotOKs keyOf (BehindEx place) B t := by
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

/-- The first look, `movabsq HCO; imulq key; mulq S_TAPP_CAP`. -/
theorem HotOKs.first_step (ht : HotOKs keyOf Ex st t) (k : BitVec 64) :
    (BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * k) * (BitVec.ofNat 64 t.limit).unsigned) >>> 64)).toNat = slotSeq t k 0 := by
  have h1 := ht.limit_lt
  have h2 := ht.n_le
  rw [mul_hi_toNat _ (by omega), slotSeq_zero ht.limit_lt]
  rfl

/-- **One slot further**, by number: `addq $1; andq S_TAPP_MASKI`. -/
theorem HotOKs.on_step (ht : HotOKs keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r.toNat = slotSeq t k n)
    (hn : (n + 1) % 4 ≠ 0 ∨ 264 ≤ n + 1) : ((r + 1#64) &&& BitVec.ofNat 64 (t.n - 1)).toNat = slotSeq t k (n + 1) := by
  have hi := slotSeq_lt t k n
  have hp := ht.n_le
  rw [slotSeq_on t k hn]
  generalize slotSeq t k n = i at hr hi ⊢
  have hn2 : t.n = 2 ^ t.lg := rfl
  rw [BitVec.toNat_and, BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : t.n - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64), hn2, Nat.and_two_pow_sub_one_eq_mod]

/-- **One slot further**, by bytes: `addq $4; andq S_TAPP_MASK`. -/
theorem HotOKs.on_step4 (ht : HotOKs keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r.toNat = 4 * slotSeq t k n)
    (hn : (n + 1) % 4 ≠ 0 ∨ 264 ≤ n + 1) :
    ((r + 4#64) &&& BitVec.ofNat 64 ((t.n - 1) * 4)).toNat = 4 * slotSeq t k (n + 1) := by
  rw [wrap_toNat t hr (slotSeq_lt t k n) ht.lg_le, slotSeq_on t k hn]

/-- **The next place**, one of the places 4 to 65: `imulq HC, %r11; mulq S_TAPP_CAP`. With `runKey4_far` for `r11`. -/
theorem HotOKs.far_step (ht : HotOKs keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r = runKey4 k (n + 1))
    (h4 : (n + 1) % 4 = 0) (h12 : 12 < n + 1) (hn : n + 1 < 264) :
    (BitVec.ofInt 64 ((BitVec.unsigned r * (BitVec.ofNat 64 t.limit).unsigned) >>> 64)).toNat = slotSeq t k (n + 1) := by
  have h1 := ht.limit_lt
  have h2 := ht.n_le
  have e : placeOf4 (n + 1) = placeOf4 n + 1 := by unfold placeOf4; omega
  have e3 : ¬ placeOf4 n + 1 ≤ 3 := by unfold placeOf4; omega
  rw [mul_hi_toNat _ (by omega), slotSeq_far ht.limit_lt k h4 hn, hr]
  unfold placeAt range placeKey runKey4
  rw [e, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _), if_neg e3]

/-- **The next place**, one of the places 1 to 3: `imulq HC, %r11; mulq S_TAPP_NEAR`. -/
theorem HotOKs.near_step (ht : HotOKs keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r = runKey4 k (n + 1))
    (h4 : (n + 1) % 4 = 0) (h12 : n + 1 ≤ 12) :
    (BitVec.ofInt 64 ((BitVec.unsigned r * (BitVec.ofNat 64 t.near).unsigned) >>> 64)).toNat = slotSeq t k (n + 1) := by
  have h1 := ht.limit_lt
  have h2 := ht.n_le
  have h3 := ht.near_le
  have e : placeOf4 (n + 1) = placeOf4 n + 1 := by unfold placeOf4; omega
  have e3 : placeOf4 n + 1 ≤ 3 := by unfold placeOf4; omega
  rw [mul_hi_toNat _ (by omega), slotSeq_far ht.limit_lt k h4 (by omega), hr]
  unfold placeAt range placeKey runKey4
  rw [e, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _), if_pos e3, Nat.min_eq_left h3]

/-- The slot by bytes, `leaq 0(,%rdx,4)`. -/
theorem HotOKs.bytes_step (ht : HotOKs keyOf Ex st t) {k : BitVec 64} {n : Nat} {r : BitVec 64} (hr : r.toNat = slotSeq t k n) :
    (r * 4#64).toNat = 4 * slotSeq t k n := by
  have hi := slotSeq_lt t k n
  have hp := ht.n_le
  rw [BitVec.toNat_mul, hr]
  simp only [BitVec.toNat_ofNat]
  omega

end ConLecheX86.Hand.Prove.Store.HotSeq
