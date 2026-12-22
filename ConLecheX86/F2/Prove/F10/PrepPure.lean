import ConLecheX86.M5.Prep

namespace ConLecheX86.F2.Prove.F10.PrepPure

open ConLecheX86.Model ConLecheX86.Model.Prep

/-! ## The front and the rest on indices -/

/-- The machine's front: slot `k` holds `5 + i` when the key `k` is picked at input index `i`, else `k`. -/
def frontIdx : List (Option Nat) → Nat → List Nat
  | [], _ => []
  | o :: ps, k => (match o with | some i => 5 + i | none => k) :: frontIdx ps (k + 1)

/-- The machine's rest: the input indices `i < n` (DECL index `5 + i`) not in `S`, increasing. -/
def restIdx (S : List Nat) (n : Nat) : List Nat :=
  ((List.range n).filter (fun i => !S.contains i)).map (5 + ·)

theorem frontIdx_length (ps : List (Option Nat)) (k : Nat) : (frontIdx ps k).length = ps.length := by
  induction ps generalizing k with
  | nil => rfl
  | cons o ps ih => simp [frontIdx, ih]

/-- Read through the records, the machine's front is M5's `frontList`. -/
theorem frontIdx_map {α : Type} [Inhabited α] (pre ds : List α) (ps : List (Option Nat)) (k : Nat)
    (hpre : pre.length = 5) (hlen : k + ps.length ≤ 5) (hps : ∀ i ∈ ps.filterMap id, i < ds.length) :
    (frontIdx ps k).map (fun j => (pre ++ ds)[j]!) = frontList ds (pre.drop k) ps := by
  induction ps generalizing k with
  | nil =>
    cases h : pre.drop k <;> simp [frontIdx, frontList]
  | cons o ps ih =>
    have hk' : k < pre.length := by simp at hlen; omega
    have hd : pre.drop k = pre[k] :: pre.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk']
    rw [hd]
    simp only [frontIdx, List.map_cons, frontList]
    congr 1
    · cases o with
      | none =>
        simp only [Option.bind_none, Option.getD_none]
        rw [getElem!_pos (pre ++ ds) k (by simp; omega), List.getElem_append_left hk']
      | some i =>
        have hi : i < ds.length := hps i (by simp)
        simp only [Option.bind_some, List.getElem?_eq_getElem hi, Option.getD_some]
        rw [getElem!_pos (pre ++ ds) (5 + i) (by simp; omega),
          List.getElem_append_right (by omega)]
        congr 1; omega
    · exact ih (k + 1) (by simp at hlen ⊢; omega) (fun i hi => hps i (by simp at hi ⊢; exact Or.inr hi))

/-- M5's `dropIdx` from an index `n`, as a filter of the positions. -/
theorem dropIdx_eq {α : Type} [Inhabited α] (S : List Nat) (ds : List α) (n : Nat) :
    dropIdx S ds n = ((List.range ds.length).filter (fun i => !S.contains (n + i))).map (fun i => ds[i]!) := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    simp only [dropIdx, Nat.add_zero, ih (n + 1)]
    have e : ((fun i => !S.contains (n + i)) ∘ Nat.succ) = (fun i => !S.contains (n + 1 + i)) := by
      funext i; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]
    rw [List.filter_map, e]
    by_cases h : S.contains n
    · simp only [h, Bool.not_true, Bool.false_eq_true, if_true, if_false]
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp [Function.comp]
    · simp only [h, Bool.not_false, if_true, Bool.false_eq_true, if_false, List.map_cons]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp [Function.comp]

/-- Read through the records, the machine's rest is M5's `dropIdx`. -/
theorem restIdx_map {α : Type} [Inhabited α] (pre ds : List α) (S : List Nat) (hpre : pre.length = 5) :
    (restIdx S ds.length).map (fun j => (pre ++ ds)[j]!) = dropIdx S ds 0 := by
  rw [dropIdx_eq, restIdx, List.map_map]
  simp only [Nat.zero_add]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_filter, List.mem_range] at hi
  simp only [Function.comp]
  rw [getElem!_pos (pre ++ ds) (5 + i) (by simp; omega), getElem!_pos ds i hi.1,
    List.getElem_append_right (by omega)]
  congr 1; omega

/-- The rest grows by one input index at a time (pass B's step). -/
theorem restIdx_succ (S : List Nat) (n : Nat) :
    restIdx S (n + 1) = restIdx S n ++ (if S.contains n then [] else [5 + n]) := by
  simp only [restIdx, List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : n ∈ S <;> simp [h]

theorem restIdx_length_le (S : List Nat) (n : Nat) : (restIdx S n).length ≤ n := by
  simp only [restIdx, List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-! ## The picks -/

/-- A pick as the machine stores it: `0` for none, `1 +` the DECL index `5 + i` for the input index `i`. -/
def enc : Option Nat → Nat
  | none => 0
  | some i => 6 + i

theorem enc_or (x : Option Nat) (b : Bool) (r : Nat) :
    enc (x.or (if b then some r else none)) = if enc x ≠ 0 then enc x else if b then 6 + r else 0 := by
  cases x <;> cases b <;> simp [enc]

/-- The picks among the first `r` input records: the machine's pick table after `r` records of pass A. -/
def pickAt (keys : List Handle) (ds : List DeclH) (r k : Nat) : Nat :=
  enc ((ds.take r).findIdx? (declaresH (keys.getD k 0)))

theorem pickAt_zero (keys : List Handle) (ds : List DeclH) (k : Nat) : pickAt keys ds 0 k = 0 := by
  simp [pickAt, enc]

/-- One more record: the pick stays, or becomes this record when it declares the key. -/
theorem pickAt_succ (keys : List Handle) (ds : List DeclH) (r k : Nat) (hr : r < ds.length) :
    pickAt keys ds (r + 1) k =
      if pickAt keys ds r k ≠ 0 then pickAt keys ds r k
      else if declaresH (keys.getD k 0) ds[r] then 6 + r else 0 := by
  simp only [pickAt]
  have e : (ds.take (r + 1)).findIdx? (declaresH (keys.getD k 0)) =
      ((ds.take r).findIdx? (declaresH (keys.getD k 0))).or
        (if declaresH (keys.getD k 0) ds[r] then some r else none) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.findIdx?_append]
    congr 1
    have hl : (ds.take r).length = r := by simp; omega
    by_cases hd : declaresH (keys.getD k 0) ds[r] = true <;> simp [List.findIdx?_cons, hd, hl]
  rw [e]
  exact enc_or _ _ _

theorem pickAt_all (keys : List Handle) (ds : List DeclH) (k : Nat) (hk : k < keys.length) :
    pickAt keys ds ds.length k = enc ((picksH keys ds)[k]?.getD none) := by
  simp [pickAt, picksH, List.getElem?_map, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD]

/-- The machine's collision test is M5's `collides`. -/
theorem nodup_filterMap_iff (ps : List (Option Nat)) :
    (ps.filterMap id).Nodup ↔ ∀ k j, k < j → j < ps.length → ps[k]? = ps[j]? → ps[k]? = some none ∨ ps[k]? = none := by
  induction ps with
  | nil => simp
  | cons o ps ih =>
    cases o with
    | none =>
      simp only [List.filterMap_cons, id]
      rw [ih]
      constructor
      · intro h k j hkj hj he
        cases k with
        | zero => left; rfl
        | succ k =>
          cases j with
          | zero => omega
          | succ j => exact h k j (by omega) (by simpa using hj) (by simpa using he)
      · intro h k j hkj hj he
        exact h (k + 1) (j + 1) (by omega) (by simpa using hj) (by simpa using he)
    | some i =>
      simp only [List.filterMap_cons, id, List.nodup_cons]
      rw [ih]
      constructor
      · rintro ⟨hn, h⟩ k j hkj hj he
        cases k with
        | zero =>
          cases j with
          | zero => omega
          | succ j =>
            exfalso; apply hn
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at he
            exact List.mem_filterMap.2 ⟨some i, List.mem_of_getElem? he.symm, rfl⟩
        | succ k =>
          cases j with
          | zero => omega
          | succ j => exact h k j (by omega) (by simpa using hj) (by simpa using he)
      · intro h
        refine ⟨fun hm => ?_, fun k j hkj hj he => h (k + 1) (j + 1) (by omega) (by simpa using hj) (by simpa using he)⟩
        obtain ⟨o, ho, hoi⟩ := List.mem_filterMap.1 hm
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem ho
        have hoi' : o = some i := hoi
        subst hoi'
        have := h 0 (j + 1) (by omega) (by simpa using hj) (by simp [List.getElem?_eq_getElem hj, hje])
        simp at this

/-! ## Pass A inside a record -/

/-- Pass A's table entry `k` inside input record `i`, after the names `nm` of it. -/
def pickIn (keys : List Handle) (ds : List DeclH) (i : Nat) (nm : List Handle) (k : Nat) : Nat :=
  if pickAt keys ds i k ≠ 0 then pickAt keys ds i k else if nm.contains (keys.getD k 0) then 6 + i else 0

theorem pickIn_nil (keys : List Handle) (ds : List DeclH) (i k : Nat) :
    pickIn keys ds i [] k = pickAt keys ds i k := by
  unfold pickIn
  by_cases h : pickAt keys ds i k = 0 <;> simp [h]

theorem pickIn_done (keys : List Handle) (ds : List DeclH) (i k : Nat) (hi : i < ds.length) :
    pickIn keys ds i (namesH ds[i]) k = pickAt keys ds (i + 1) k := by
  rw [pickAt_succ _ _ _ _ hi]; rfl

/-- The machine's step of pass A on one name with flag number `f`: slot `f - 1` (when `1 ≤ f ≤ 5`) gets `1 + r`
if it is empty. -/
def stepT (cs : List (BitVec 32)) (f r : Nat) : List (BitVec 32) :=
  if 1 ≤ f ∧ f ≤ 5 ∧ cs.getD (f - 1) 0#32 = 0#32 then cs.set (f - 1) (BitVec.ofNat 32 (r + 1)) else cs

theorem stepT_length (cs : List (BitVec 32)) (f r : Nat) : (stepT cs f r).length = cs.length := by
  unfold stepT; split <;> simp

theorem stepT_drop5 (cs : List (BitVec 32)) (f r : Nat) : (stepT cs f r).drop 5 = cs.drop 5 := by
  unfold stepT; split
  · rename_i h; rw [List.drop_set_of_lt (by omega)]
  · rfl

theorem stepT_ok (keys : List Handle) (ds : List DeclH) (i : Nat) (nm : List Handle) (n : Handle)
    (cs : List (BitVec 32)) (f : Nat) (hlen : 5 ≤ cs.length) (hi : 6 + i < 2 ^ 32)
    (hcs : ∀ k < 5, (cs.getD k 0#32).toNat = pickIn keys ds i nm k)
    (hf : ∀ k < 5, (f = k + 1 ↔ keys.getD k 0 = n)) :
    ∀ k < 5, ((stepT cs f (5 + i)).getD k 0#32).toNat = pickIn keys ds i (nm ++ [n]) k := by
  intro k hk
  have hc : ∀ j, (nm ++ [n]).contains j = (nm.contains j || j == n) := by
    intro j; simp only [List.contains_append, List.contains_cons, List.contains_nil, Bool.or_false]
  have hne : ∀ k' < 5, f ≠ k' + 1 → keys.getD k' 0 ≠ n := fun k' hk' h1 h2 => h1 ((hf k' hk').mpr h2)
  have hsame : keys.getD k 0 ≠ n → pickIn keys ds i (nm ++ [n]) k = pickIn keys ds i nm k := by
    intro h; unfold pickIn; rw [hc, beq_eq_false_iff_ne.mpr h, Bool.or_false]
  unfold stepT
  split
  · rename_i hcond
    obtain ⟨h1, h6, h0⟩ := hcond
    by_cases hkk : k = f - 1
    · subst hkk
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hz := hcs (f - 1) hk
      rw [h0] at hz
      have hkey : keys.getD (f - 1) 0 = n := (hf (f - 1) hk).mp (by omega)
      simp only [BitVec.toNat_zero] at hz
      unfold pickIn at hz ⊢
      rw [hc, hkey]
      split at hz
      · omega
      · rename_i hp
        split at hz
        · omega
        · rename_i hnm
          rw [if_neg hp]
          simp only [beq_self_eq_true, Bool.or_true, if_true]
          omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
        hcs k hk, hsame (hne k hk (by omega))]
  · rename_i hcond
    by_cases hf6 : 1 ≤ f ∧ f ≤ 5
    · by_cases hkk : k = f - 1
      · subst hkk
        have hnz : cs.getD (f - 1) 0#32 ≠ 0#32 := fun h => hcond ⟨hf6.1, hf6.2, h⟩
        have hkey : keys.getD (f - 1) 0 = n := (hf (f - 1) hk).mp (by omega)
        rw [hcs (f - 1) hk]
        have hpos : pickIn keys ds i nm (f - 1) ≠ 0 := by
          rw [← hcs (f - 1) hk]; intro h; exact hnz (BitVec.eq_of_toNat_eq (by simpa using h))
        unfold pickIn at hpos ⊢
        rw [hc, hkey]
        split
        · rfl
        · rename_i hp
          split at hpos
          · contradiction
          · split at hpos
            · rename_i hnm; rw [hkey] at hnm; have hnm2 : n ∈ nm := by simpa using hnm
              simp [hnm2]
            · contradiction
      · rw [hcs k hk, hsame (hne k hk (by omega))]
    · rw [hcs k hk, hsame (hne k hk (by omega))]

end ConLecheX86.F2.Prove.F10.PrepPure
