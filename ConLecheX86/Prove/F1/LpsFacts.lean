import ConLecheX86.Prove.F1.PaLps

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaLps

/-- The u32 slot `j` of a word list (slot `2 i` is the low half of word `i`). -/
def u32of (A : List (BitVec 64)) (j : Nat) : Nat := (A.getD (j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32

theorem getD_set_other {A : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) :
    (A.set i v).getD j 0#64 = A.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_same {A : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < A.length) :
    (A.set i v).getD i 0#64 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem u32of_setU32_eq (A : List (BitVec 64)) (j : Nat) (v : BitVec 32) (h : j / 2 < A.length) :
    u32of (setU32 A j v) j = v.toNat := by
  unfold u32of setU32
  rw [getD_set_same h, toNat_putW _ _ _ _ (by rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    simp [hj, Width.bytes])]
  have hX := (A.getD (j / 2) 0#64).isLt
  have hV := v.isLt
  simp only [Width.bytes] at *
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp only [hj, Nat.reducePow, Nat.reduceMul] at * <;>
    omega

theorem u32of_setU32_ne (A : List (BitVec 64)) {j j' : Nat} (v : BitVec 32) (hne : j' ≠ j) :
    u32of (setU32 A j v) j' = u32of A j' := by
  unfold u32of setU32
  by_cases hw : j' / 2 = j / 2
  · by_cases h : j / 2 < A.length
    · rw [hw, getD_set_same h, toNat_putW _ _ _ _ (by rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
        simp [hj, Width.bytes])]
      have hX := (A.getD (j / 2) 0#64).isLt
      have hV := v.isLt
      have hpar : j' % 2 ≠ j % 2 := by omega
      simp only [Width.bytes] at *
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
        rcases Nat.mod_two_eq_zero_or_one j' with hj' | hj' <;>
        simp only [hj, hj', Nat.reducePow, Nat.reduceMul] at * <;> omega
    · rw [List.set_eq_of_length_le (by omega)]
  · rw [getD_set_other (Ne.symm hw)]

theorem u32of_fillU32_below (A : List (BitVec 64)) (j0 : Nat) (vs : List (BitVec 32)) {j' : Nat} (hj : j' < j0) :
    u32of (fillU32 A j0 vs) j' = u32of A j' := by
  induction vs generalizing A j0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [fillU32]
    rw [ih _ _ (by omega), u32of_setU32_ne _ _ (by omega)]

theorem u32of_fillU32 (A : List (BitVec 64)) (j0 : Nat) (vs : List (BitVec 32)) {i : Nat} (hi : i < vs.length)
    (hA : (j0 + vs.length - 1) / 2 < A.length) : u32of (fillU32 A j0 vs) (j0 + i) = vs[i].toNat := by
  induction vs generalizing A j0 i with
  | nil => simp at hi
  | cons v vs ih =>
    simp only [fillU32]
    rcases i with _ | i
    · simp only [Nat.add_zero]
      rw [u32of_fillU32_below _ _ _ (by omega), u32of_setU32_eq _ _ _ (by
        simp only [List.length_cons] at hA; omega)]
      rfl
    · simp only [List.length_cons] at hi hA
      rw [show j0 + (i + 1) = j0 + 1 + i by omega, ih _ _ (by omega) (by rw [setU32_length]; omega)]
      rfl

/-- The handles `pa_lps` writes: NAMEMAP's cells at the ids. -/
def hsOf (x : Args) : List Handle := x.ids.map (fun id => (x.m.nm.cells.getD id.toNat 0#32).toNat)

theorem vals_full (x : Args) : vals x x.ids.length = x.ids.map (fun id => x.m.nm.cells.getD id.toNat 0#32) := by
  simp [vals]

theorem lpsOut_getD (x : Args) (hroom : x.d.top + wN x ≤ x.d.bw.length) {j : Nat} (hj : j < wN x) :
    (lpsOut x).getD (x.d.top + j) 0#64 = (area x x.ids.length).getD j 0#64 := by
  have hA : (area x x.ids.length).length = wN x := by
    rw [area, fillU32_length]; exact area0_length x hroom
  have ht : (x.d.bw.take x.d.top).length = x.d.top := by simp; omega
  simp only [lpsOut, List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by omega), ht, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]

/-- **The words below the old top are kept.** -/
theorem lpsOut_keep (x : Args) (hroom : x.d.top + wN x ≤ x.d.bw.length) :
    BlkKeep x.d.bw (lpsOut x) x.d.top := by
  have hA : (area x x.ids.length).length = wN x := by
    rw [area, fillU32_length]; exact area0_length x hroom
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [lpsOut, List.length_append, List.length_take, List.length_drop, hA]; omega
  · simp only [lpsOut, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]

theorem lpsOut_at (x : Args) (hroom : x.d.top + wN x ≤ x.d.bw.length) (hk : x.ids.length < 2 ^ 32) :
    LpsAt (lpsOut x) (x.d.top + wN x) x.d.top (hsOf x) := by
  have hA : (area0 x).length = wN x := area0_length x hroom
  have hw : wN x = (x.ids.length + 2) / 2 := rfl
  have hu : ∀ j, j / 2 < wN x → u32At (lpsOut x) x.d.top j = u32of (area x x.ids.length) j := by
    intro j hj
    simp only [u32At, u32of]
    rw [lpsOut_getD x hroom hj]
  have hlen : (BitVec.ofNat 32 x.ids.length :: vals x x.ids.length).length = x.ids.length + 1 := by
    simp [vals]
  refine ⟨by simp [hsOf, lpsWords, wN], ?_, fun i hi => ?_⟩
  · rw [hu 0 (by omega)]
    have := u32of_fillU32 (area0 x) 0 (BitVec.ofNat 32 x.ids.length :: vals x x.ids.length) (i := 0)
      (by rw [hlen]; omega) (by rw [hlen, hA]; omega)
    simp only [Nat.zero_add] at this
    simp only [area, this, hsOf, List.length_map, List.getElem_cons_zero, BitVec.toNat_ofNat]
    omega
  · simp only [hsOf, List.length_map] at hi
    rw [hu (i + 1) (by omega)]
    have := u32of_fillU32 (area0 x) 0 (BitVec.ofNat 32 x.ids.length :: vals x x.ids.length) (i := i + 1)
      (by rw [hlen]; omega) (by rw [hlen, hA]; omega)
    simp only [Nat.zero_add] at this
    unfold area
    rw [this]
    simp only [List.getElem_cons_succ, hsOf, vals_full, List.getElem_map]

/-- **The model's list of handles**: `levelParams.mapM (lk p.names)` succeeds with `hsOf x` when every id is
bound (the post's facts) and NAMEMAP holds the names (`MapOK`). -/
theorem lps_mapM (x : Args) (hmap : MapOK x.names x.m.nm x.m.nn x.m.cap)
    (hb : ∀ i (hi : i < x.ids.length), (x.ids[i]).toNat < x.m.nn) :
    (x.ids.map BitVec.toNat).mapM (lk x.names) = .ok (hsOf x) := by
  unfold hsOf
  generalize x.ids = l at hb
  induction l with
  | nil => rfl
  | cons id l ih =>
    have h0 : id.toNat < x.names.size := by have := hb 0 (by simp); rw [← hmap.size]; simpa using this
    have hl : (x.m.nm.cells.getD id.toNat 0#32).toNat = x.names[id.toNat] := hmap.cell _ h0
    simp only [List.map_cons, List.mapM_cons, lk, Array.getElem?_eq_getElem h0]
    rw [ih (fun i hi => by
      have := hb (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ] using this)]
    simp only [hl]; rfl

/-- **The declaration area after the call is still `DeclsOK`** (records point below the old top). -/
theorem DeclsOK.lps {ds : Array DeclH} (x : Args) (h : DeclsOK ds x.d) (hroom : x.d.top + wN x ≤ x.d.bcap) :
    DeclsOK ds (lpsD x) where
  size := h.size
  dlen := h.dlen
  nle := h.nle
  cap58 := h.cap58
  blen := by
    simp only [lpsD]; have := (lpsOut_keep x (by rw [h.blen]; exact hroom)).1; rw [this, h.blen]
  tle := by simp only [lpsD]; exact hroom
  bcap32 := h.bcap32
  recs := fun k hk => by
    simp only [lpsD, RecAt]
    exact (h.recs k hk).keep (lpsOut_keep x (by rw [h.blen]; exact hroom)) (by omega)

end ConLecheX86.Prove.F1.PaLps
