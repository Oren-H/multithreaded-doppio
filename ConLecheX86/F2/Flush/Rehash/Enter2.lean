import ConLecheX86.FlushCone.Prove.Cap16.RehashStage
import ConLecheX86.F2.Store.GenBehind

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Hand.Prove.Store.HotNear

namespace ConLecheX86.F2.Flush.Rehash

/-- The live nodes below `P` with `p`, which may read the node's own handle. -/
def handleCount (st : Store) (P : Nat) (p : Nat → Node → Bool) : Nat :=
  (List.range P).countP (fun h => match st.node? h with | some v => p h v | none => false)

/-- The node `v` at `h` is of the kind and does not stand behind its younger child. -/
def enters (keyOf : Node → Option (BitVec 64)) (h : Nat) (v : Node) : Bool :=
  (keyOf v).isSome && decide (h ≠ placeApp v)

/-- The nodes of the kind below `P` that are entered. -/
def enterCount (st : Store) (P : Nat) (keyOf : Node → Option (BitVec 64)) : Nat := handleCount st P (enters keyOf)

/-- The node `v` at `h` is a let that stands right behind its youngest child, as a test (`LetBehind`). -/
def letBehindB (st : Store) (h : Nat) : Node → Bool
  | .e (.letE a b c) =>
    match st.node? (max (max a b) c) with
    | some n => (n.small || n.isLet) &&
        decide (h = max (max a b) c + n.units + (max (max a b) c + n.units) % 2)
    | none => false
  | _ => false

theorem letBehindB_iff {st : Store} {h : Nat} {v : Node} : letBehindB st h v = true ↔ LetBehind st h v := by
  constructor
  · intro hb
    unfold letBehindB at hb
    split at hb
    · rename_i a b c
      split at hb
      · rename_i n hn
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hb
        exact ⟨a, b, c, n, rfl, hn, (Bool.or_eq_true _ _).mp h1, of_decide_eq_true h2⟩
      · cases hb
    · cases hb
  · rintro ⟨a, b, c, n, rfl, hn, hk, he⟩
    simp only [letBehindB]
    rw [hn]
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.or_eq_true _ _).mpr hk, decide_eq_true he⟩

theorem letBehindB_false {st : Store} {h : Nat} {v : Node} : letBehindB st h v = false ↔ ¬ LetBehind st h v := by
  rw [← letBehindB_iff]
  cases letBehindB st h v <;> simp

/-- A node that is no let. -/
theorem letBehindB_notLet {st : Store} {h : Nat} {v : Node} (hl : v.isLet = false) : letBehindB st h v = false :=
  letBehindB_false.mpr (fun hb => by have := hb.isLet; rw [hl] at this; cases this)

/-- A let is the node with tag 8. -/
theorem isLet_of_tag {v : Node} (h : tagOf v = 8) : v.isLet = true := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h <;> first | rfl | omega
  | l l => cases l <;> simp only [tagOf] at h <;> omega
  | ls us => simp only [tagOf] at h; omega
  | n n => cases n <;> simp only [tagOf] at h <;> omega
  | s y => simp only [tagOf] at h; omega
  | bs y => simp only [tagOf] at h; omega

theorem notLet_of_tag {v : Node} (h : tagOf v ≠ 8) : v.isLet = false := by
  cases v with
  | e e => cases e <;> first | rfl | exact absurd rfl h
  | l l => cases l <;> rfl
  | n n => cases n <;> rfl
  | _ => rfl

theorem letBehindB_tag {st : Store} {h : Nat} {v : Node} (ht : tagOf v ≠ 8) : letBehindB st h v = false :=
  letBehindB_notLet (notLet_of_tag ht)

/-- The nodes below `P` that are entered in T_GEN. -/
def genEnterCount (st : Store) (P : Nat) : Nat := handleCount st P (fun h v => inGen v && !letBehindB st h v)

variable {keyOf : Node → Option (BitVec 64)} {st : Store} {p : Nat → Node → Bool}

theorem handleCount_succ (st : Store) (P : Nat) (p : Nat → Node → Bool) :
    handleCount st (P + 1) p = handleCount st P p +
      (if (match st.node? P with | some v => p P v | none => false) = true then 1 else 0) := by
  unfold handleCount
  rw [List.range_succ, List.countP_append]
  simp only [List.countP_cons, List.countP_nil, Nat.zero_add]

/-- Handles with no node do not count. -/
theorem handleCount_gap {a b : Nat} (hab : a ≤ b) (hg : ∀ j, a ≤ j → j < b → st.node? j = none) :
    handleCount st b p = handleCount st a p := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ n ih =>
    rcases Nat.lt_or_ge n a with h1 | h1
    · rw [show a = n + 1 by omega]
    · rw [handleCount_succ, ih (by omega) (fun j hj1 hj2 => hg j hj1 (by omega)), hg n h1 (by omega)]
      simp

/-- The count only grows with the handle. -/
theorem handleCount_mono {a b : Nat} (hab : a ≤ b) : handleCount st a p ≤ handleCount st b p := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge n a with h1 | h1
    · rw [show a = n + 1 by omega]; exact Nat.le_refl _
    · rw [handleCount_succ]
      have := ih (by omega)
      omega

/-- No node at `h`: the count is the same one handle on. -/
theorem handleCount_pad {h : Nat} (hn : st.nodes[h]? = none) (p : Nat → Node → Bool) :
    handleCount st (h + 1) p = handleCount st h p := by
  have h0 : st.node? h = none := by
    unfold ConLecheX86.Model.Store.node?; rw [hn]; rfl
  rw [handleCount_succ, h0]
  simp

/-- The count one node on (units). -/
theorem handleCount_step2 {i sz : Nat} {ent : Entry} (hwf : st.WF2) (hP : st.nodes[i]? = some ent)
    (hsz : ent.node.units = sz) (p : Nat → Node → Bool) :
    handleCount st (i + sz) p = handleCount st i p + (if p i ent.node = true then 1 else 0) := by
  have hpos : 1 ≤ sz := by have := Node.units_pos ent.node; omega
  have hnode : st.node? i = some ent.node := by
    unfold ConLecheX86.Model.Store.node?; rw [hP]; rfl
  have hgap : handleCount st (i + sz) p = handleCount st (i + 1) p := by
    refine handleCount_gap (by omega) (fun j hj1 hj2 => ?_)
    unfold ConLecheX86.Model.Store.node?
    rcases hn : st.nodes[j]? with _ | e
    · rfl
    · exfalso
      have hap : i + ent.node.units ≤ j := hwf.apart i ent j e hP hn (by ((try simp only [Handle] at *); omega))
      ((try simp only [Handle] at *); omega)
  rw [hgap, handleCount_succ, hnode]

theorem enterCount_mono {a b : Nat} (hab : a ≤ b) : enterCount st a keyOf ≤ enterCount st b keyOf := handleCount_mono hab

theorem enterCount_pad {h : Nat} (hn : st.nodes[h]? = none) (keyOf : Node → Option (BitVec 64)) :
    enterCount st (h + 1) keyOf = enterCount st h keyOf := handleCount_pad hn _

theorem enterCount_step2 {i sz : Nat} {ent : Entry} (hwf : st.WF2) (hP : st.nodes[i]? = some ent)
    (hsz : ent.node.units = sz) (keyOf : Node → Option (BitVec 64)) :
    enterCount st (i + sz) keyOf = enterCount st i keyOf + (if enters keyOf i ent.node = true then 1 else 0) :=
  handleCount_step2 hwf hP hsz _

theorem genEnterCount_mono {a b : Nat} (hab : a ≤ b) : genEnterCount st a ≤ genEnterCount st b := handleCount_mono hab

theorem genEnterCount_pad {h : Nat} (hn : st.nodes[h]? = none) : genEnterCount st (h + 1) = genEnterCount st h :=
  handleCount_pad hn _

/-- A node that takes no place in T_GEN does not count: another kind, or a let behind its youngest child. -/
theorem genEnterCount_other {i sz : Nat} {ent : Entry} (hwf : st.WF2) (hP : st.nodes[i]? = some ent)
    (hsz : ent.node.units = sz) (hk : inGen ent.node = false ∨ letBehindB st i ent.node = true) :
    genEnterCount st (i + sz) = genEnterCount st i := by
  unfold genEnterCount
  rw [handleCount_step2 hwf hP hsz]
  rcases hk with hk | hk <;> simp [hk]

/-- A node that is entered in T_GEN counts. -/
theorem genEnterCount_one {i sz : Nat} {ent : Entry} (hwf : st.WF2) (hP : st.nodes[i]? = some ent)
    (hsz : ent.node.units = sz) (hk : inGen ent.node = true) (hb : letBehindB st i ent.node = false) :
    genEnterCount st (i + sz) = genEnterCount st i + 1 := by
  unfold genEnterCount
  rw [handleCount_step2 hwf hP hsz]
  simp [hk, hb]

/-- A node of another kind does not count. -/
theorem enterCount_other {i sz : Nat} {ent : Entry} (hwf : st.WF2) (hP : st.nodes[i]? = some ent)
    (hsz : ent.node.units = sz) (hk : keyOf ent.node = none) :
    enterCount st (i + sz) keyOf = enterCount st i keyOf := by
  rw [enterCount_step2 hwf hP hsz]
  simp [enters, hk]

/-- A node behind its younger child does not count. -/
theorem enterCount_behind {i sz : Nat} {ent : Entry} (hwf : st.WF2) (hP : st.nodes[i]? = some ent)
    (hsz : ent.node.units = sz) (hb : placeApp ent.node = i) (keyOf : Node → Option (BitVec 64)) :
    enterCount st (i + sz) keyOf = enterCount st i keyOf := by
  rw [enterCount_step2 hwf hP hsz]
  simp [enters, hb]

/-- A node of the kind that does not stand behind its younger child counts. -/
theorem enterCount_one {i sz : Nat} {ent : Entry} {k : BitVec 64} (hwf : st.WF2) (hP : st.nodes[i]? = some ent)
    (hsz : ent.node.units = sz) (hk : keyOf ent.node = some k) (hb : placeApp ent.node ≠ i) :
    enterCount st (i + sz) keyOf = enterCount st i keyOf + 1 := by
  rw [enterCount_step2 hwf hP hsz]
  simp [enters, hk, Ne.symm hb]

/-- **Room for the rehash, T_APP**: the nodes that are entered are no more than the limit of the table that stands for the store. -/
theorem _root_.ConLecheX86.Hand.Prove.Store.HotSeq.HotOKs.enterCount_le {t : HotImg} (hwf : st.WF)
    (ht : ConLecheX86.Hand.Prove.Store.HotSeq.HotOKs keyOf (BehindEx placeApp) st t) (P : Nat) : enterCount st P keyOf ≤ t.limit := by
  unfold enterCount handleCount
  rw [List.countP_eq_length_filter]
  refine ht.others_le hwf (List.nodup_range.filter _) (fun h hh => ?_)
  have hp := (List.mem_filter.mp hh).2
  cases hv : st.node? h with
  | none => rw [hv] at hp; cases hp
  | some v =>
    rw [hv] at hp
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hp
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨v, k, rfl, hk, fun hx => (of_decide_eq_true h2 : h ≠ placeApp v) hx⟩

/-- **Room for the rehash, T_LAM and T_PI**: the nodes that are entered are no more than the limit of the table that stands for the store. -/
theorem _root_.ConLecheX86.Hand.Prove.Store.HotWay.HotOKw.enterCount_le {W : ConLecheX86.Hand.Prove.Store.HotWay.Way} {t : HotImg} (hwf : st.WF)
    (ht : ConLecheX86.Hand.Prove.Store.HotWay.HotOKw W keyOf (BehindEx placeApp) st t) (P : Nat) : enterCount st P keyOf ≤ t.limit := by
  unfold enterCount handleCount
  rw [List.countP_eq_length_filter]
  refine ht.others_le hwf (List.nodup_range.filter _) (fun h hh => ?_)
  have hp := (List.mem_filter.mp hh).2
  cases hv : st.node? h with
  | none => rw [hv] at hp; cases hp
  | some v =>
    rw [hv] at hp
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hp
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨v, k, rfl, hk, fun hx => (of_decide_eq_true h2 : h ≠ placeApp v) hx⟩

/-- **Room for the rehash in T_GEN**: the nodes that are entered are no more than the limit. -/
theorem _root_.ConLecheX86.Prove.Store.GenOKx.enterCount_le {t : GenImg} (hwf : st.WF) (ht : GenOKx st t) (P : Nat) :
    genEnterCount st P ≤ t.limit := by
  unfold genEnterCount handleCount
  rw [List.countP_eq_length_filter]
  refine ht.others_le hwf (List.nodup_range.filter _) (fun h hh => ?_)
  have hp := (List.mem_filter.mp hh).2
  cases hv : st.node? h with
  | none => rw [hv] at hp; cases hp
  | some v =>
    rw [hv] at hp
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hp
    exact ⟨v, rfl, h1, letBehindB_false.mp (by simpa using h2)⟩

end ConLecheX86.F2.Flush.Rehash
