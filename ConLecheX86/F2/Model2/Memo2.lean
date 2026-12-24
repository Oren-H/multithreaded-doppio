module

public import ConLecheX86.M3k.Model
public import ConLecheX86.F2.Model2.Flush2

@[expose] public section

namespace ConLecheX86.Model

structure Lim2 where
  t1 : Nat
  t2 : Nat
deriving DecidableEq, Repr

/-- The number of rows of a plain memo whose key is a 12-byte node of `st`. -/
def Memo.smallCount (st : Store) (t : Memo Handle Handle) : Nat :=
  (t.map.filter fun k _ => st.smallAt k).size

def Memo.put2 (st : Store) (lim : Nat) (t : Memo Handle Handle) (k v : Handle) : Memo Handle Handle :=
  if st.smallAt k = true ∧ t.get? k = none ∧ lim ≤ t.smallCount st then t else t.put k v

/-- The count of T1M: `t1`'s keys that are 12-byte nodes of the state's store. -/
def RState.cnt1 (s : RState) : Nat := s.t1.smallCount s.store

/-- The count of T2M: `t2`'s keys that are 12-byte nodes of the state's store. -/
def RState.cnt2 (s : RState) : Nat := s.t2.smallCount s.store

def RState.putURaw2 (L : Lim2) (s : RState) (eager : Bool) (sl : Slot) (k v : Handle) : RState :=
  match eager, sl with
  | false, .whnfCore => { s with t2 := s.t2.put2 s.store L.t2 k v }
  | false, .infer => { s with t1 := s.t1.put2 s.store L.t1 k v }
  | _, _ => s.putURaw eager sl k v

def xLogOfF2 (inLen : Nat) : Nat := max 24 (min 31 (clog2 (inLen >>> 8)))

def pairLogOfF2 (inLen : Nat) : Nat := max 16 (min 26 (clog2 (inLen >>> 8)))

def localLogOfF2 (inLen : Nat) : Nat := max 12 (min 21 (clog2 (inLen >>> 8)))

def RState.init2 (st : Store) (inLen : Nat) : RState :=
  { store := st, sideLog := sideLogOf inLen, xLog := xLogOfF2 inLen, pairLog := pairLogOfF2 inLen,
    localLog := localLogOfF2 inLen, hm := HmSt.entry 2147483648, strict := false }

/-! ## The count -/

section Count

variable {st : Store} {t : Memo Handle Handle}

theorem Memo.smallCount_put_new {k v : Handle} (hs : st.smallAt k = true) (hn : t.get? k = none) :
    (t.put k v).smallCount st = t.smallCount st + 1 := by
  unfold Memo.smallCount Memo.put
  have hnot : k ∉ t.map.filter (fun k _ => st.smallAt k) := by
    rw [Std.HashMap.mem_filter]; rintro ⟨h, -⟩
    exact absurd hn (by simp only [Memo.get?]; exact Option.ne_none_iff_isSome.mpr (Std.HashMap.isSome_getElem?_iff_mem.mpr h))
  have he : Std.HashMap.Equiv ((t.map.insert k v).filter (fun k _ => st.smallAt k)) ((t.map.filter (fun k _ => st.smallAt k)).insert k v) := by
    apply Std.HashMap.Equiv.of_forall_getElem?_eq; intro k'
    rw [Std.HashMap.getElem?_filter', Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert,
      Std.HashMap.getElem?_filter']
    by_cases hk : k = k'
    · subst hk; simp [hs]
    · simp [hk]
  rw [he.size_eq, Std.HashMap.size_insert, if_neg hnot]

theorem Memo.smallCount_put_old {k v : Handle} (ho : t.get? k ≠ none) :
    (t.put k v).smallCount st = t.smallCount st := by
  unfold Memo.smallCount Memo.put
  by_cases hs : st.smallAt k = true
  · have hin : k ∈ t.map.filter (fun k _ => st.smallAt k) := by
      rw [Std.HashMap.mem_filter]
      refine ⟨Std.HashMap.isSome_getElem?_iff_mem.mp (Option.ne_none_iff_isSome.mp ho), ?_⟩
      simpa using hs
    have he : Std.HashMap.Equiv ((t.map.insert k v).filter (fun k _ => st.smallAt k)) ((t.map.filter (fun k _ => st.smallAt k)).insert k v) := by
      apply Std.HashMap.Equiv.of_forall_getElem?_eq; intro k'
      rw [Std.HashMap.getElem?_filter', Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert,
        Std.HashMap.getElem?_filter']
      by_cases hk : k = k'
      · subst hk; simp [hs]
      · simp [hk]
    rw [he.size_eq, Std.HashMap.size_insert, if_pos hin]
  · have he : Std.HashMap.Equiv ((t.map.insert k v).filter (fun k _ => st.smallAt k)) (t.map.filter (fun k _ => st.smallAt k)) := by
      apply Std.HashMap.Equiv.of_forall_getElem?_eq; intro k'
      rw [Std.HashMap.getElem?_filter', Std.HashMap.getElem?_insert, Std.HashMap.getElem?_filter']
      by_cases hk : k = k'
      · subst hk; simp [hs]
      · simp [hk]
    rw [he.size_eq]

theorem Memo.smallCount_put_large {k v : Handle} (hs : st.smallAt k = false) :
    (t.put k v).smallCount st = t.smallCount st := by
  unfold Memo.smallCount Memo.put
  have he : Std.HashMap.Equiv ((t.map.insert k v).filter (fun k _ => st.smallAt k)) (t.map.filter (fun k _ => st.smallAt k)) := by
    apply Std.HashMap.Equiv.of_forall_getElem?_eq; intro k'
    rw [Std.HashMap.getElem?_filter', Std.HashMap.getElem?_insert, Std.HashMap.getElem?_filter']
    by_cases hk : k = k'
    · subst hk; simp [hs]
    · simp [hk]
  rw [he.size_eq]

/-- The count of the second form's put: one more exactly at a new 12-byte key below the limit. -/
theorem Memo.smallCount_put2 (lim : Nat) (k v : Handle) :
    (t.put2 st lim k v).smallCount st =
      if st.smallAt k = true ∧ t.get? k = none ∧ t.smallCount st < lim then t.smallCount st + 1
      else t.smallCount st := by
  unfold Memo.put2
  by_cases hs : st.smallAt k = true
  · by_cases hn : t.get? k = none
    · by_cases hl : lim ≤ t.smallCount st
      · rw [if_pos ⟨hs, hn, hl⟩, if_neg (by omega)]
      · rw [if_neg (by omega), if_pos ⟨hs, hn, by omega⟩, Memo.smallCount_put_new hs hn]
    · rw [if_neg (fun h => hn h.2.1), if_neg (fun h => hn h.2.1), Memo.smallCount_put_old hn]
  · rw [if_neg (fun h => hs h.1), if_neg (fun h => hs h.1), Memo.smallCount_put_large (by simpa using hs)]

/-- A count is a function of the keys' nodes only: a store that keeps the node of every key keeps the count. -/
theorem Memo.smallCount_congr {st st' : Store}
    (h : ∀ k, t.get? k ≠ none → st'.smallAt k = st.smallAt k) : t.smallCount st' = t.smallCount st := by
  unfold Memo.smallCount
  have he : Std.HashMap.Equiv (t.map.filter (fun k _ => st'.smallAt k)) (t.map.filter (fun k _ => st.smallAt k)) := by
    apply Std.HashMap.Equiv.of_forall_getElem?_eq; intro k'
    rw [Std.HashMap.getElem?_filter', Std.HashMap.getElem?_filter']
    cases hk : t.map[k']? with
    | none => rfl
    | some w =>
      have := h k' (by simp [Memo.get?, hk])
      simp [this]
  rw [he.size_eq]

/-- A memo none of whose keys is a 12-byte node of `st` has count 0. -/
theorem Memo.smallCount_eq_zero (h : ∀ k, t.get? k ≠ none → st.smallAt k = false) : t.smallCount st = 0 := by
  unfold Memo.smallCount
  have he : Std.HashMap.Equiv (t.map.filter (fun k _ => st.smallAt k)) ((∅ : Std.HashMap Handle Handle)) := by
    apply Std.HashMap.Equiv.of_forall_getElem?_eq; intro k'
    rw [Std.HashMap.getElem?_filter', Std.HashMap.getElem?_empty]
    cases hk : t.map[k']? with
    | none => rfl
    | some w =>
      have := h k' (by simp [Memo.get?, hk])
      simp [this]
  rw [he.size_eq, Std.HashMap.size_empty]

end Count

/-- The X-record put leaves the plain memos and the store. -/
theorem RState.xPut_fields (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).t1 = s.t1 ∧ (s.xPut k f).t2 = s.t2 ∧ (s.xPut k f).store = s.store := by
  unfold RState.xPut
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- Every put of the second form other than the two plain arms leaves the plain memos and the store. -/
theorem RState.putURaw2_other_fields (L : Lim2) (s : RState) {e : Bool} {sl : Slot}
    (hn : ¬(e = false ∧ (sl = .infer ∨ sl = .whnfCore))) (k v : Handle) :
    (s.putURaw2 L e sl k v).t1 = s.t1 ∧ (s.putURaw2 L e sl k v).t2 = s.t2 ∧
      (s.putURaw2 L e sl k v).store = s.store := by
  cases e <;> cases sl <;> simp at hn <;> first | exact ⟨rfl, rfl, rfl⟩ | exact RState.xPut_fields _ _ _

/-- **The count law: what the text must keep for the side-table counts**. The
text's counter of T1M (`S_T1M_COUNT`) is `cnt1` and that of T2M (`S_T2M_COUNT`) is `cnt2` at every point of a
run, because each moves as these do:
1. a plain-infer put (`kr_type_put`) of a NEW key of a 12-byte node below the limit adds one to `cnt1`; an
   overwrite of a key already there, a put that the limit drops, and a put of any other key leave it;
2. the same for a plain-whnfCore put (`kr_wcore_put`) and `cnt2`;
3. a plain put of one table leaves the other's count;
4. every other memo put (the X-record slots, the slots the machine does not keep) leaves both;
5. a store that keeps the kind of every key's node (an intern, which only adds nodes) leaves both;
6. the flush (`cap_zero_side`) sets both to 0, given that the flushed store keeps the node of every kept handle;
7. both are 0 at the entry. -/
theorem RState.count_law (L : Lim2) (s : RState) :
    (∀ k v, (s.putURaw2 L false .infer k v).cnt1 =
        if s.store.smallAt k = true ∧ s.t1.get? k = none ∧ s.cnt1 < L.t1 then s.cnt1 + 1 else s.cnt1) ∧
    (∀ k v, (s.putURaw2 L false .whnfCore k v).cnt2 =
        if s.store.smallAt k = true ∧ s.t2.get? k = none ∧ s.cnt2 < L.t2 then s.cnt2 + 1 else s.cnt2) ∧
    (∀ k v, (s.putURaw2 L false .infer k v).cnt2 = s.cnt2 ∧ (s.putURaw2 L false .whnfCore k v).cnt1 = s.cnt1) ∧
    (∀ e sl k v, ¬(e = false ∧ (sl = .infer ∨ sl = .whnfCore)) →
        (s.putURaw2 L e sl k v).cnt1 = s.cnt1 ∧ (s.putURaw2 L e sl k v).cnt2 = s.cnt2) ∧
    (∀ st' : Store, (∀ k, (s.t1.get? k ≠ none ∨ s.t2.get? k ≠ none) → st'.smallAt k = s.store.smallAt k) →
        ({ s with store := st' } : RState).cnt1 = s.cnt1 ∧ ({ s with store := st' } : RState).cnt2 = s.cnt2) ∧
    (∀ (K : Handle → Bool) (st' : Store), (∀ k, K k = true → st'.node? k = s.store.node? k) →
        (s.flushT2 K st').cnt1 = 0 ∧ (s.flushT2 K st').cnt2 = 0) ∧
    (∀ (st : Store) (inLen : Nat), (RState.init2 st inLen).cnt1 = 0 ∧ (RState.init2 st inLen).cnt2 = 0) := by
  refine ⟨fun k v => Memo.smallCount_put2 (st := s.store) (t := s.t1) L.t1 k v,
    fun k v => Memo.smallCount_put2 (st := s.store) (t := s.t2) L.t2 k v,
    fun k v => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro e sl k v hn
    have h := RState.putURaw2_other_fields L s hn k v
    unfold RState.cnt1 RState.cnt2
    rw [h.1, h.2.1, h.2.2]; exact ⟨rfl, rfl⟩
  · intro st' h
    exact ⟨Memo.smallCount_congr (fun k hk => h k (Or.inl hk)),
      Memo.smallCount_congr (fun k hk => h k (Or.inr hk))⟩
  · intro K st' hK
    have hsm : ∀ k, K k = true → st'.smallAt k = s.store.smallAt k := fun k hk => by
      simp only [Store.smallAt, hK k hk]
    constructor
    · apply Memo.smallCount_eq_zero; intro k hk
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hk
      obtain ⟨-, hp⟩ := Memo.get?_keep hw
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      show st'.smallAt k = false
      rw [hsm k hp.1.1]; exact hp.2
    · apply Memo.smallCount_eq_zero; intro k hk
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hk
      obtain ⟨-, hp⟩ := Memo.get?_keep hw
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      show st'.smallAt k = false
      rw [hsm k hp.1.1]; exact hp.2
  · intro st inLen
    exact ⟨Memo.smallCount_eq_zero (fun k hk => absurd Memo.get?_empty hk),
      Memo.smallCount_eq_zero (fun k hk => absurd Memo.get?_empty hk)⟩

end ConLecheX86.Model

def ConLecheX86.F2Copy.Param.memo : ConLecheX86.Model.Lim2 := ⟨0, 0⟩
