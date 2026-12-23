import ConLecheX86.Hand.Memo.RangeT2Helpers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3.T2M
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

/-- A word of a list after another word is set. -/
theorem gset_ne {l : List (BitVec 64)} {j n : Nat} (a : BitVec 64) (h : j ≠ n) :
    (l.set j a).getD n 0 = l.getD n 0 := by
  rw [InstMemo.getD_set_eq]; simp [h]

/-- The word of a list just set. -/
theorem gset_eq {l : List (BitVec 64)} {j : Nat} (a : BitVec 64) (h : j < l.length) :
    (l.set j a).getD j 0 = a := by
  rw [InstMemo.getD_set_eq]; simp [h]

/-- A key word past the entries is 0. -/
theorem kv_zero' {K : List Nat} {e d : Nat} {vs : List Nat} (hK : K = imKey2 e d vs) {i : Nat} (hi1 : 1 ≤ i)
    (hi : (vs.length + 1) / 2 + 1 ≤ i) (hi6 : i < 7) : kv K i = 0#64 := by
  subst hK
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  unfold kv imKey2
  have hl := packW_length vs.reverse
  rw [List.length_reverse] at hl
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    List.getElem?_replicate]
  split <;> rfl

/-- The slot's word 5 written with the key's word 4. -/
theorem miss2_5 {m : TblImg} {Y : BitVec 64} {K : List Nat} {ws : List (BitVec 64)} (hY : SlotIn2 m Y)
    (h : Miss2 m Y K 4 ws) {v : BitVec 64} (hv : v = kv K 4) : Miss2 m Y K 5 (ws.set (Y.toNat / 8 + 5) v) := by
  obtain ⟨hl, ho, h4, -, -, -⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := h4 (by omega)
  unfold SlotIn2 at hY
  have hlt : Y.toNat / 8 + 5 < ws.length := by rw [hl]; omega
  refine ⟨by rw [List.length_set, hl], fun n hn => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ => ?_,
    fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · rw [gset_ne _ (by omega)]; exact ho n hn
  · rw [gset_ne _ (by omega)]; exact h0
  · rw [gset_ne _ (by omega)]; exact h1
  · rw [gset_ne _ (by omega)]; exact h2
  · rw [gset_ne _ (by omega)]; exact h3
  · rw [gset_eq _ hlt, hv]

/-- The slot's word 6 written with the key's word 5. -/
theorem miss2_6 {m : TblImg} {Y : BitVec 64} {K : List Nat} {ws : List (BitVec 64)} (hY : SlotIn2 m Y)
    (h : Miss2 m Y K 5 ws) {v : BitVec 64} (hv : v = kv K 5) : Miss2 m Y K 6 (ws.set (Y.toNat / 8 + 6) v) := by
  obtain ⟨hl, ho, h4, h5, -, -⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := h4 (by omega)
  have h5' := h5 (by omega)
  unfold SlotIn2 at hY
  have hlt : Y.toNat / 8 + 6 < ws.length := by rw [hl]; omega
  refine ⟨by rw [List.length_set, hl], fun n hn => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ => ?_, fun _ => ?_,
    fun h => absurd h (by omega)⟩
  · rw [gset_ne _ (by omega)]; exact ho n hn
  · rw [gset_ne _ (by omega)]; exact h0
  · rw [gset_ne _ (by omega)]; exact h1
  · rw [gset_ne _ (by omega)]; exact h2
  · rw [gset_ne _ (by omega)]; exact h3
  · rw [gset_ne _ (by omega)]; exact h5'
  · rw [gset_eq _ hlt, hv]

/-- The slot's word 7 written with the key's word 6. -/
theorem miss2_7 {m : TblImg} {Y : BitVec 64} {K : List Nat} {ws : List (BitVec 64)} (hY : SlotIn2 m Y)
    (h : Miss2 m Y K 6 ws) {v : BitVec 64} (hv : v = kv K 6) : Miss2 m Y K 7 (ws.set (Y.toNat / 8 + 7) v) := by
  obtain ⟨hl, ho, h4, h5, h6, -⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := h4 (by omega)
  have h5' := h5 (by omega)
  have h6' := h6 (by omega)
  unfold SlotIn2 at hY
  have hlt : Y.toNat / 8 + 7 < ws.length := by rw [hl]; omega
  refine ⟨by rw [List.length_set, hl], fun n hn => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩
  · rw [gset_ne _ (by omega)]; exact ho n hn
  · rw [gset_ne _ (by omega)]; exact h0
  · rw [gset_ne _ (by omega)]; exact h1
  · rw [gset_ne _ (by omega)]; exact h2
  · rw [gset_ne _ (by omega)]; exact h3
  · rw [gset_ne _ (by omega)]; exact h5'
  · rw [gset_ne _ (by omega)]; exact h6'
  · rw [gset_eq _ hlt, hv]

/-- The key words written into the slot at `Y` of the table `ws2`. -/
def keyed4 (ws : List (BitVec 64)) (Y : BitVec 64) (a b c d : BitVec 64) : List (BitVec 64) :=
  (((ws.set (Y.toNat / 8) a).set (Y.toNat / 8 + 1) b).set (Y.toNat / 8 + 2) c).set (Y.toNat / 8 + 3) d

/-- The slot's words 0-3 written with the key's words 0-3. -/
theorem miss2_4 {m : TblImg} {Y : BitVec 64} {K : List Nat} (hY : SlotIn2 m Y) {a b c d : BitVec 64}
    (ha : a = kv K 0) (hb : b = kv K 1) (hc : c = kv K 2) (hd : d = kv K 3) :
    Miss2 m Y K 4 (keyed4 m.ws2 Y a b c d) := by
  unfold SlotIn2 at hY
  unfold keyed4
  have l0 : Y.toNat / 8 < m.ws2.length := by omega
  refine ⟨by simp only [List.length_set], fun n hn => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩,
    fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · rw [gset_ne _ (by omega), gset_ne _ (by omega), gset_ne _ (by omega), gset_ne _ (by omega)]
  · rw [gset_ne _ (by omega), gset_ne _ (by omega), gset_ne _ (by omega), gset_eq _ l0, ha]
  · rw [gset_ne _ (by omega), gset_ne _ (by omega), gset_eq _ (by simp only [List.length_set]; omega), hb]
  · rw [gset_ne _ (by omega), gset_eq _ (by simp only [List.length_set]; omega), hc]
  · rw [gset_eq _ (by simp only [List.length_set]; omega), hd]

/-- The byte offset of `top - N` from the start `top - 4 k` of the entries, as the stepper writes it. -/
theorem ofs_eq {k N : Nat} (hN : N ≤ 4 * k) (hk : 4 * k < 2 ^ 64) :
    (BitVec.ofNat 64 (4 * k) - BitVec.ofNat 64 N).toNat = 4 * k - N := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A compare for equality that failed, against the register's known value. -/
theorem rdx_ne {r : BitVec 64} {n : Nat} (h : (r == BitVec.ofNat 64 n) = false) (hr : r.toNat = n) : False := by
  have e : r = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [hr, BitVec.toNat_ofNat]; have := r.isLt; omega
  simp [e] at h

/-- A compare for equality that held: the register's value. -/
theorem rdx_of_eq {r : BitVec 64} {n : Nat} (h : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : r.toNat = n := by
  rw [h, BitVec.toNat_ofNat]; omega

/-- An unsigned compare `c < r` that failed: `r ≤ c`. -/
theorem ult_false_le {r : BitVec 64} {c n : Nat} (h : (BitVec.ofNat 64 c).ult r = false) (hr : r.toNat = n)
    (hc : c < 2 ^ 64) : n ≤ c := by
  have h1 := ult_eq h
  simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
  omega

/-- An unsigned compare `c < r` that held. -/
theorem ult_true_lt {r : BitVec 64} {c n : Nat} (h : (BitVec.ofNat 64 c).ult r = true) (hr : r.toNat = n)
    (hc : c < 2 ^ 64) : c < n := by
  have h1 := ult_eq h
  simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1
  omega

variable [XHost]

/-- The state with `r9` written as the value it is known to hold. -/
theorem wpS_r9 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {a : BitVec 64} (h9 : s.regs.r9.toBitVec = a)
    (hw : wpS p Q E { s with regs := { s.regs with r9 := ⟨a⟩ } } M) : wpS p Q E s M := by
  subst h9
  exact hw

end ConLecheX86.F2.Prove.Kept.RangeMF3.T2M
