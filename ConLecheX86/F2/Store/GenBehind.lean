import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.GenWay

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left)

variable {st st' : Store}

/-- A fixed node of a kind that is always entered in T_GEN: any fixed node but a let. -/
def _root_.ConLecheX86.Model.Node.entered (v : Node) : Bool := genFixed v && !v.isLet

theorem fixed_of_entered {v : Node} (h : v.entered = true) : genFixed v = true := (Bool.and_eq_true _ _ ▸ h).1

theorem notLet_of_entered {v : Node} (h : v.entered = true) : v.isLet = false := by
  have := (Bool.and_eq_true _ _ ▸ h : genFixed v = true ∧ (!v.isLet) = true).2
  simpa using this

/-- A node of a kind with no third key word is no let. -/
theorem notLet_of_key3 {v : Node} (h : genKey3 v = false) : v.isLet = false := by
  cases v with
  | e e => cases e <;> first | rfl | (simp [genKey3] at h)
  | _ => rfl

/-- A chunk is no let. -/
theorem notLet_of_var {v : Node} (h : genVar v = true) : v.isLet = false := by
  cases v with
  | e e => cases e <;> first | rfl | (simp [genVar] at h)
  | _ => rfl

/-- **The node `v` at `h` is a let that stands right behind its youngest child.** -/
def LetBehind (st : Store) (h : Nat) (v : Node) : Prop :=
  ∃ (a b c : Handle) (n : Node), v = .e (.letE a b c) ∧ st.node? (max (max a b) c) = some n ∧
    (n.small = true ∨ n.isLet = true) ∧ h = max (max a b) c + n.units + (max (max a b) c + n.units) % 2

theorem LetBehind.isLet {h : Nat} {v : Node} (hb : LetBehind st h v) : v.isLet = true := by
  obtain ⟨a, b, c, n, rfl, -⟩ := hb
  rfl

/-- It is a fact of the nodes that the store has: a store that keeps them keeps it. -/
theorem LetBehind.mono {h : Nat} {v : Node} (hb : LetBehind st h v)
    (hn : ∀ g w, st.node? g = some w → st'.node? g = some w) : LetBehind st' h v := by
  obtain ⟨a, b, c, n, hv, hy, hk, he⟩ := hb
  exact ⟨a, b, c, n, hv, hn _ _ hy, hk, he⟩

/-! ## The table's law -/

/-- `GenOK` over the path with 66 homes (`GenImg.way`), but for the lets that stand right behind their youngest child. The log
is at most 31: a count of 32 bits does not come round. -/
structure GenOKx (st : Store) (t : GenImg) : Prop where
  lg_pos : 1 ≤ t.lg
  lg_le31 : t.lg ≤ 31
  len : t.slots.length = t.n
  count : t.count = t.occ
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  sound : ∀ i, i < t.n → t.slot i ≠ 0#64 →
    ∃ v, st.node? (t.hdl i) = some v ∧ inGen v = true ∧ t.slot i = slotWord v (t.hdl i)
  complete : ∀ (h : Handle) (v : Node), st.node? h = some v → inGen v = true → LetBehind st h v ∨
    ∃ d, t.slot (t.way v d) = slotWord v h ∧ ∀ e, e < d → t.slot (t.way v e) ≠ 0#64
  lg_ge3 : 3 ≤ t.lg
  al8 : t.base.toNat % 8 = 0
  nowrap : t.base.toNat + 8 * t.n ≤ 2 ^ 64
  /-- The first home lies in the table's first `2 ^ flg` places. -/
  flg_ge3 : 3 ≤ t.flg
  flg_le : t.flg ≤ t.lg

section Law

variable {t : GenImg}

theorem GenOKx.lg_le (hg : GenOKx st t) : t.lg ≤ 56 := Nat.le_trans hg.lg_le31 (by decide)

theorem GenOKx.n_le (hg : GenOKx st t) : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hg.lg_le31

/-- A count of 32 bits does not come round. -/
theorem GenOKx.seqLen_lt (hg : GenOKx st t) : t.seqLen < 2 ^ 32 := by
  have := hg.n_le
  unfold GenImg.seqLen
  omega

/-- An empty slot exists (the count is below the capacity). -/
theorem GenOKx.exists_zero (hg : GenOKx st t) : ∃ i, i < t.n ∧ t.slot i = 0#64 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i, i < t.n → (t.slot i != 0#64) = true := by
    intro i hi
    have : t.slot i ≠ 0#64 := fun h0 => hno ⟨i, hi, h0⟩
    simpa using this
  have hocc : t.occ = t.n := filter_range_all hall
  have h1 := hg.count
  have h2 := hg.limit
  have h3 := hg.limit_lt
  omega

/-- **The end of the loop**: every path meets an empty slot within `520 + n` steps. -/
theorem GenOKx.exists_empty (hg : GenOKx st t) (v : Node) : ∃ d, d < t.seqLen ∧ t.slot (t.way v d) = 0#64 := by
  obtain ⟨i, hi, hz⟩ := hg.exists_zero
  obtain ⟨d, hd, he⟩ := path_meets (home := t.homeW v) hi
  exact ⟨d, hd, by show t.slot (path t.n (t.homeW v) d) = _; rw [he]; exact hz⟩

/-- If the first `d + 1` slots of a path are occupied, there is one more to look at. -/
theorem GenOKx.next_lt (hg : GenOKx st t) {v : Node} {d : Nat} (hb : ∀ e, e < d + 1 → t.slot (t.way v e) ≠ 0#64) :
    d + 1 < t.seqLen := by
  refine Nat.lt_of_not_le fun hc => ?_
  obtain ⟨de, hde, hz⟩ := hg.exists_empty v
  exact hb de (by omega) hz

/-- An occupied slot: a live T_GEN node at a handle in `[1, 2^32)`, its low half the node's `hash32`. -/
theorem GenOKx.occupied (hg : GenOKx st t) (hwf : st.WF) {i : Nat} (hi : i < t.n) (hs : t.slot i ≠ 0#64) :
    ∃ v, st.node? (t.hdl i) = some v ∧ inGen v = true ∧ 1 ≤ t.hdl i ∧ t.hdl i < 2 ^ 32 ∧
      t.hdl i + v.words ≤ st.top ∧ (t.slot i).toNat % 2 ^ 32 = hash32 v := by
  obtain ⟨v, hv, hin, hsw⟩ := hg.sound i hi hs
  have hb := handle_bounds hwf hv
  have hsp := gen_span hwf hv
  simp only [Handle] at hb
  refine ⟨v, hv, hin, hb.1, hb.2, hsp.2, ?_⟩
  rw [hsw]
  exact slotWord_low hb.2

/-- **A MISS**: the search met an empty slot after slots that hold other nodes; if `v` is in the store, it is a let behind its
youngest child. -/
theorem GenOKx.absent_or (hg : GenOKx st t) (hwf : st.WF) {v : Node} (hin : inGen v = true) {d : Nat}
    (hz : t.slot (t.way v d) = 0#64)
    (hprev : ∀ e, e < d → st.node? (t.hdl (t.way v e)) ≠ some v) {h : Handle} (hv : st.node? h = some v) :
    LetBehind st h v := by
  rcases hg.complete h v hv hin with hx | ⟨d', hsl, hpre⟩
  · exact hx
  exfalso
  have hb := handle_bounds hwf hv
  simp only [Handle] at hb
  rcases Nat.lt_trichotomy d' d with hlt | heq | hgt
  · apply hprev d' hlt
    have e : t.hdl (t.way v d') = h := by
      unfold GenImg.hdl
      rw [hsl]
      exact slotWord_hdl hb.2
    rw [e]
    exact hv
  · subst heq
    rw [hsl] at hz
    exact slotWord_ne_zero hb.1 hb.2 hz
  · exact hpre d hgt hz

/-- A MISS of a node that is no let: it is not in the store. -/
theorem GenOKx.absent (hg : GenOKx st t) (hwf : st.WF) {v : Node} (hin : inGen v = true)
    (hl : v.isLet = false) {d : Nat} (hz : t.slot (t.way v d) = 0#64)
    (hprev : ∀ e, e < d → st.node? (t.hdl (t.way v e)) ≠ some v) : ∀ h, st.node? h ≠ some v := by
  intro h hv
  have := (hg.absent_or hwf hin hz hprev hv).isLet
  rw [hl] at this; cases this

/-- **A MISS of a let**, when it does not stand behind its youngest child: it is not in the store. -/
theorem GenOKx.absent_let (hg : GenOKx st t) (hwf : st.WF) {v : Node} (hin : inGen v = true)
    (hl : ∀ h, st.node? h = some v → ¬ LetBehind st h v) {d : Nat} (hz : t.slot (t.way v d) = 0#64)
    (hprev : ∀ e, e < d → st.node? (t.hdl (t.way v e)) ≠ some v) : ∀ h, st.node? h ≠ some v :=
  fun h hv => hl h hv (hg.absent_or hwf hin hz hprev hv)

/-- T_GEN after a miss path: the empty slot that the search reached holds the new node. -/
theorem GenOKx.put_fix (hg : GenOKx st t) (hwf : st.WF) {v : Node} (hin : inGen v = true)
    {st' : Store} (hnode' : ∀ g, st'.node? g = if g = st.top then some v else st.node? g)
    (htop : st.top < 2 ^ 32) {d : Nat} (hz : t.slot (t.way v d) = 0#64)
    (hnz : ∀ e, e < d → t.slot (t.way v e) ≠ 0#64) (hlim : t.count < t.limit) :
    GenOKx st' (t.put (t.way v d) (slotWord v st.top)) := by
  obtain ⟨j, hj⟩ : ∃ j, j = t.way v d := ⟨_, rfl⟩
  rw [← hj] at hz ⊢
  have hjn : j < t.n := by rw [hj]; exact t.way_lt _ _
  have hlen := hg.len
  have hjl : j < t.slots.length := by rw [hlen]; exact hjn
  have htop1 := hwf.top_pos
  have hsw0 : slotWord v st.top ≠ 0#64 := slotWord_ne_zero htop1 htop
  have hself : (t.put j (slotWord v st.top)).slot j = slotWord v st.top := t.put_slot_self hjl
  have hkeep : ∀ m, t.slot m ≠ 0#64 → (t.put j (slotWord v st.top)).slot m ≠ 0#64 := by
    intro m hm
    by_cases hmj : m = j
    · subst hmj; rw [hself]; exact hsw0
    · rw [t.put_slot_ne hmj]; exact hm
  refine ⟨hg.lg_pos, hg.lg_le31, ?_, ?_, ?_, hg.limit_lt, ?_, ?_, hg.lg_ge3, hg.al8, hg.nowrap, hg.flg_ge3, hg.flg_le⟩
  · show (t.slots.set j _).length = t.n
    rw [List.length_set]; exact hlen
  · show t.count + 1 =
      ((List.range t.n).filter (fun i => (t.put j (slotWord v st.top)).slot i != 0#64)).length
    rw [hg.count]
    symm
    apply filter_range_update (j := j)
    · simp [hz]
    · simp only [hself, bne_iff_ne, ne_eq]; exact hsw0
    · intro i hij
      rw [t.put_slot_ne hij]
    · exact hjn
  · show t.count + 1 ≤ t.limit
    omega
  · intro i hi hs
    by_cases hij : i = j
    · subst hij
      have hh : (t.put i (slotWord v st.top)).hdl i = st.top := by
        unfold GenImg.hdl; rw [hself]; exact slotWord_hdl htop
      rw [hh, hself]
      refine ⟨v, ?_, hin, rfl⟩
      rw [hnode', ite_eq_left rfl]
    · have hs' : t.slot i ≠ 0#64 := by rwa [t.put_slot_ne hij] at hs
      have hh : (t.put j (slotWord v st.top)).hdl i = t.hdl i := by
        unfold GenImg.hdl; rw [t.put_slot_ne hij]
      rw [hh, t.put_slot_ne hij]
      obtain ⟨v', hv', hin', hsw⟩ := hg.sound i hi hs'
      refine ⟨v', ?_, hin', hsw⟩
      have := gen_span hwf hv'
      have := Node.words_pos v'
      rw [hnode', ite_eq_right (by simp only [Handle] at *; omega)]
      exact hv'
  · intro h v' hv' hin'
    rw [hnode'] at hv'
    rw [GenImg.put_way]
    by_cases hh : h = st.top
    · rw [ite_eq_left hh] at hv'
      obtain rfl := Option.some.inj hv'
      refine Or.inr ⟨d, ?_, ?_⟩
      · rw [← hj, hself, hh]
      · intro e he; exact hkeep _ (hnz e he)
    · rw [ite_eq_right hh] at hv'
      rcases hg.complete h v' hv' hin' with hx | ⟨d', hsl, hpre⟩
      · refine Or.inl (hx.mono (fun g w hgw => ?_))
        have hlt := (handle_bounds hwf hgw)
        have hsp := gen_span hwf hgw
        have := Node.words_pos w
        rw [hnode', ite_eq_right (by simp only [Handle] at *; omega)]
        exact hgw
      right
      have hb := handle_bounds hwf hv'
      simp only [Handle] at hb
      have hne : t.way v' d' ≠ j := by
        intro e
        rw [e, hz] at hsl
        exact slotWord_ne_zero hb.1 hb.2 hsl.symm
      refine ⟨d', ?_, ?_⟩
      · rw [t.put_slot_ne hne]; exact hsl
      · intro e he; exact hkeep _ (hpre e he)

/-- **The same nodes**: a store with the same nodes, whatever else it changed. -/
theorem GenOKx.congr (hg : GenOKx st t) (he : ∀ g : Handle, st'.node? g = st.node? g) : GenOKx st' t :=
  ⟨hg.lg_pos, hg.lg_le31, hg.len, hg.count, hg.limit, hg.limit_lt,
    fun i hi hs => by obtain ⟨v, hv, h1⟩ := hg.sound i hi hs; exact ⟨v, (he _).trans hv, h1⟩,
    fun h v hv hin => (hg.complete h v ((he h).symm.trans hv) hin).imp (fun hx => hx.mono (fun g w hw => (he g).trans hw)) id,
    hg.lg_ge3, hg.al8, hg.nowrap, hg.flg_ge3, hg.flg_le⟩

/-- **Nodes are added that take no slot**: nodes of other kinds, and lets behind their youngest child. -/
theorem GenOKx.add_other (hg : GenOKx st t) (hold : ∀ h v, st.node? h = some v → st'.node? h = some v)
    (hnew : ∀ h v, st'.node? h = some v → st.node? h = some v ∨ inGen v = false ∨ LetBehind st' h v) : GenOKx st' t := by
  refine ⟨hg.lg_pos, hg.lg_le31, hg.len, hg.count, hg.limit, hg.limit_lt, ?_, ?_, hg.lg_ge3, hg.al8, hg.nowrap, hg.flg_ge3, hg.flg_le⟩
  · intro i hi hs
    obtain ⟨v, hv, h1⟩ := hg.sound i hi hs
    exact ⟨v, hold _ _ hv, h1⟩
  · intro h v hv hin
    rcases hnew h v hv with hv' | h0 | hx
    · exact (hg.complete h v hv' hin).imp (fun hx => hx.mono hold) id
    · rw [h0] at hin; cases hin
    · exact Or.inl hx

/-- **One node more, without a slot**: the stores agree but at `i`, where the old one has none. -/
theorem GenOKx.grow {A B : Store} {i : Nat} (h : GenOKx A t)
    (he : ∀ g : Handle, (g : Nat) ≠ i → B.node? g = A.node? g) (hA : A.node? i = none)
    (hk : ∀ v, B.node? i = some v → inGen v = false ∨ LetBehind B i v) : GenOKx B t := by
  refine h.add_other (fun g v hv => ?_) (fun g v hv => ?_)
  · by_cases hi : (g : Nat) = i
    · have hg : g = i := hi
      rw [hg, hA] at hv; cases hv
    · rw [he g hi]; exact hv
  · by_cases hi : (g : Nat) = i
    · have hg : g = i := hi
      rw [hg] at hv ⊢
      exact Or.inr (hk v hv)
    · rw [he g hi] at hv; exact Or.inl hv

/-- **Room for all others**: the live nodes of T_GEN's kinds that do not stand behind their youngest child are no more than
the limit. -/
theorem GenOKx.others_le (hwf : st.WF) (hg : GenOKx st t) {hs : List Handle} (hnd : hs.Nodup)
    (hin : ∀ h ∈ hs, ∃ v, st.node? h = some v ∧ inGen v = true ∧ ¬ LetBehind st h v) : hs.length ≤ t.limit := by
  have hsub : hs ⊆ ((List.range t.n).filter (fun i => t.slot i != 0#64)).map t.hdl := by
    intro h hh
    obtain ⟨v, hv, hi, hx⟩ := hin h hh
    obtain ⟨d, hsl, -⟩ := (hg.complete h v hv hi).resolve_left hx
    have hb := handle_bounds hwf hv
    simp only [Handle] at hb
    refine List.mem_map.mpr ⟨t.way v d,
      List.mem_filter.mpr ⟨List.mem_range.mpr (t.way_lt _ _), ?_⟩, ?_⟩
    · show (t.slot (t.way v d) != 0#64) = true
      rw [hsl]
      exact bne_iff_ne.mpr (slotWord_ne_zero hb.1 hb.2)
    · unfold GenImg.hdl
      rw [hsl]
      exact slotWord_hdl hb.2
  have hle := ConLecheX86.Hand.Prove.Store.HotNear.nodup_len_le hnd hsub
  rw [List.length_map] at hle
  exact Nat.le_trans hle (Nat.le_trans (Nat.le_of_eq hg.count.symm) hg.limit)

/-- The first look: the hash of the node, `shrq` by the first range's shift, `andq $-8`. -/
theorem GenOKx.first_step (hg : GenOKx st t) (v : Node) :
    ((genH64 v >>> (61 - t.flg)) &&& 18446744073709551608#64).toNat = 8 * t.way v 0 :=
  GenImg.first_step hg.flg_le hg.lg_le31 v

/-- **One slot further**, by bytes: `addq $8; andq S_TGEN_MASK`. -/
theorem GenOKx.on_step (hg : GenOKx st t) {v : Node} {n : Nat} {r : BitVec 64} (hr : r.toNat = 8 * t.way v n)
    (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) :
    ((r + 8#64) &&& BitVec.ofNat 64 ((t.n - 1) * 8)).toNat = 8 * t.way v (n + 1) :=
  GenImg.on_step hg.lg_le31 hr hn

/-- **The next home**, by bytes, from the fold's end `w` times `HC`. -/
theorem GenOKx.far_step (hg : GenOKx st t) {v : Node} {n : Nat} {w : BitVec 64}
    (hw : w = (wayWords v).foldl foldW (BitVec.ofNat 64 (placeOf (n + 1)))) (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    (((HC * w) >>> (61 - t.lg)) &&& 18446744073709551608#64).toNat = 8 * t.way v (n + 1) :=
  GenImg.far_step hg.lg_ge3 hg.lg_le31 hw h16 hn

end Law

end ConLecheX86.Prove.Store
