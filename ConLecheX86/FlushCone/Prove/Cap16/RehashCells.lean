import ConLecheX86.FlushCone.Prove.Cap16.RehashZero

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16

/-- A hot table once `cap_zero_words` and the count store have run: every slot empty, no entry. -/
def clearHot (t : HotImg) : HotImg := { t with count := 0, slots := List.replicate t.n 0#32 }

/-- T_GEN once `cap_zero_words` and the count store have run. -/
def clearGen (t : GenImg) : GenImg := { t with count := 0, slots := List.replicate t.n 0#64 }

@[simp] theorem clearHot_base (t : HotImg) : (clearHot t).base = t.base := rfl
@[simp] theorem clearHot_lg (t : HotImg) : (clearHot t).lg = t.lg := rfl
@[simp] theorem clearHot_limit (t : HotImg) : (clearHot t).limit = t.limit := rfl
@[simp] theorem clearHot_count (t : HotImg) : (clearHot t).count = 0 := rfl
@[simp] theorem clearGen_base (t : GenImg) : (clearGen t).base = t.base := rfl
@[simp] theorem clearGen_lg (t : GenImg) : (clearGen t).lg = t.lg := rfl
@[simp] theorem clearGen_limit (t : GenImg) : (clearGen t).limit = t.limit := rfl
@[simp] theorem clearGen_count (t : GenImg) : (clearGen t).count = 0 := rfl

/-- Every slot of a cleared table is empty. -/
theorem getD_replicate_zero32 (k j : Nat) : ((List.replicate k (0#32)).getD j 0).toNat = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem getD_replicate_zero64 (k j : Nat) : (List.replicate k (0#64)).getD j 0 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem clearHot_slot (t : HotImg) (i : Nat) : (clearHot t).slot i = 0 := by
  simp only [clearHot, HotImg.slot]
  exact getD_replicate_zero32 _ _

/-- Every slot of a cleared T_GEN is empty. -/
theorem clearGen_slot (t : GenImg) (i : Nat) : (clearGen t).slot i = 0#64 := by
  simp only [clearGen, GenImg.slot]
  exact getD_replicate_zero64 _ _

/-- A cleared table has the length its capacity asks for. -/
@[simp] theorem clearHot_len (t : HotImg) : (clearHot t).slots.length = (clearHot t).n := by
  simp only [clearHot, HotImg.n, List.length_replicate]

/-- A cleared T_GEN has the length its capacity asks for. -/
@[simp] theorem clearGen_len (t : GenImg) : (clearGen t).slots.length = (clearGen t).n := by
  simp only [clearGen, GenImg.n, List.length_replicate]

theorem store32_eq_heap32 (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    simp only [ConLecheX86.Prove.Store.pointsToWords32, X86WP.Heap.pointsToWords32, ih]

/-- **A hot table's cells, its slots as 64-bit words**: what one call of `cap_zero_words` is handed. -/
theorem hotCells_words (S o0 o1 o2 o3 o4 : BitVec 64) (t : HotImg) (hlen : t.slots.length = t.n)
    (hlg : 1 ≤ t.lg) :
    HotCells S o0 o1 o2 o3 o4 t =
      (((S + o0) ↦₆₄ t.base) ∗ ((S + o1) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 4)) ∗
        ((S + o2) ↦₆₄ BitVec.ofNat 64 (62 - t.lg)) ∗ ((S + o3) ↦₆₄ BitVec.ofNat 64 t.count) ∗
        ((S + o4) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ (t.base ↦₆₄* join32 t.slots)) := by
  have heven : t.slots.length % 2 = 0 := by
    rw [hlen]
    have : (2 : Nat) ∣ t.n := by
      obtain ⟨j, hj⟩ : ∃ j, t.lg = j + 1 := ⟨t.lg - 1, by omega⟩
      exact ⟨2 ^ j, by simp only [HotImg.n, hj, Nat.pow_succ]; omega⟩
    omega
  unfold HotCells
  rw [store32_eq_heap32, hot_cells_as_words t.base t.slots heven]

/-- **T_GEN once zeroed.** -/
theorem genCells_cleared (S : BitVec 64) (t : GenImg) :
    GenCells S (clearGen t) =
      (((S + 320#64) ↦₆₄ t.base) ∗ ((S + 328#64) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
        ((S + 336#64) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ ((S + 344#64) ↦₆₄ BitVec.ofNat 64 0) ∗
        ((S + 352#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ (t.base ↦₆₄* List.replicate t.n 0#64)) := by
  unfold GenCells
  simp only [clearGen, GenImg.n]

variable [XHost]

theorem zwArgs_hot (t : HotImg) (s : MachineData)
    (hlen : t.slots.length = t.n) (hlg4 : 4 ≤ t.lg) (hlg56 : t.lg ≤ 56)
    (hal : t.base.toNat % 8 = 0) (hwrap : t.base.toNat + 4 * t.n ≤ 2 ^ 64)
    (hrdi : s.regs.rdi.toBitVec = t.base)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 ((t.n - 1) * 4) + 4#64) :
    ZeroSide.zwC.args ⟨t.base, join32 t.slots⟩ s := by
  have hn : t.n = 2 ^ t.lg := rfl
  have hn56 : (2 : Nat) ^ t.lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hlg56
  obtain ⟨c, hc1, hc⟩ := two_pow_sixteen hlg4
  have heven : t.slots.length % 2 = 0 := by omega
  have hjlen : (join32 t.slots).length = t.n / 2 := by rw [length_join32 _ heven, hlen]
  refine ⟨hal, hot_words_len t.slots (hlen.trans hn) hlg4, ?_, hrdi, ?_⟩
  · show t.base.toNat + 8 * (join32 t.slots).length ≤ 2 ^ 64
    rw [hjlen]; omega
  · show s.regs.rsi.toBitVec.toNat = 8 * (join32 t.slots).length
    rw [hrsi, hjlen, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- **The same for T_GEN**, whose slots are 64-bit already: the mask word is `(n - 1) * 8` and `rsi` is `8 n`. -/
theorem zwArgs_gen (t : GenImg) (s : MachineData)
    (hlen : t.slots.length = t.n) (hlg3 : 3 ≤ t.lg) (hlg56 : t.lg ≤ 56)
    (hal : t.base.toNat % 8 = 0) (hwrap : t.base.toNat + 8 * t.n ≤ 2 ^ 64)
    (hrdi : s.regs.rdi.toBitVec = t.base)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 ((t.n - 1) * 8) + 8#64) :
    ZeroSide.zwC.args ⟨t.base, t.slots⟩ s := by
  have hn : t.n = 2 ^ t.lg := rfl
  have hn56 : (2 : Nat) ^ t.lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hlg56
  obtain ⟨c, hc1, hc⟩ := two_pow_eight hlg3
  refine ⟨hal, gen_words_len t.slots (hlen.trans hn) hlg3, ?_, hrdi, ?_⟩
  · show t.base.toNat + 8 * t.slots.length ≤ 2 ^ 64
    rw [hlen]; omega
  · show s.regs.rsi.toBitVec.toNat = 8 * t.slots.length
    rw [hrsi, hlen, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- **The bytes one hot table's call writes**, from `StoreAcc`'s own field for that table: the call's
`8 * (join32 slots).length` bytes are the table's `4 * n`. -/
theorem zwAcc_hot (t : HotImg) (s : MachineData) (hlen : t.slots.length = t.n) (hlg4 : 4 ≤ t.lg)
    (h : WrOK t.base (4 * t.n)) : ZeroSide.zwC.acc ⟨t.base, join32 t.slots⟩ s := by
  obtain ⟨c, hc1, hc⟩ := two_pow_sixteen hlg4
  have hn : t.n = 2 ^ t.lg := rfl
  have heven : t.slots.length % 2 = 0 := by omega
  show WrOK t.base (8 * (join32 t.slots).length)
  rw [length_join32 _ heven, hlen, show 8 * (t.n / 2) = 4 * t.n by omega]
  exact h

/-- **The bytes T_GEN's call writes**: `GenAcc` exactly. -/
theorem zwAcc_gen (t : GenImg) (s : MachineData) (hlen : t.slots.length = t.n)
    (h : GenAcc t) : ZeroSide.zwC.acc ⟨t.base, t.slots⟩ s := by
  show WrOK t.base (8 * t.slots.length)
  rw [hlen]
  exact h

end ConLecheX86.Prove.Cap16
