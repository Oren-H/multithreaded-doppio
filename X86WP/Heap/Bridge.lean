module

public import X86WP.Heap.Bytes
public import X86WP.Core
import all Kraken.Mem
import all Kraken.Separation

@[expose] public section

namespace X86WP.Heap

open SepProp

/-! ## The link and unions -/

namespace Heap

theorem KMatches.union_left {h₁ h₂ : Heap} {m : Mem 64} (hm : (h₁.union h₂).KMatches m) :
    h₁.KMatches m := by
  intro a c hc; apply hm a c; simp [hc]

theorem KMatches.union_right {h₁ h₂ : Heap} {m : Mem 64} (hd : h₁.Disjoint h₂)
    (hm : (h₁.union h₂).KMatches m) : h₂.KMatches m := by
  rw [union_comm hd] at hm; exact hm.union_left

theorem KMatches.union {h₁ h₂ : Heap} {m : Mem 64} (h1 : h₁.KMatches m) (h2 : h₂.KMatches m) :
    (h₁.union h₂).KMatches m := by
  intro a c hc
  simp only [union_phys] at hc
  cases hh : h₁.phys a with
  | none => rw [hh] at hc; exact h2 a c (by simpa using hc)
  | some c' => rw [hh] at hc; simp at hc; subst hc; exact h1 a _ hh

theorem bytesK_phys_at (k : BitVec 8 → HeapCell) (a : BitVec 64) (bs : List (BitVec 8)) (i : Nat)
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    (bytesK k a bs).phys (a + BitVec.ofNat 64 i) = some (k bs[i]) := by
  have h : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
  simp only [bytesK, h, hi, dif_pos]

theorem bytesK_phys_none {k : BitVec 8 → HeapCell} {a x : BitVec 64} {bs : List (BitVec 8)}
    (hx : ¬ (x - a).toNat < bs.length) : (bytesK k a bs).phys x = none := by
  simp only [bytesK, dif_neg hx]

end Heap

/-! ## Lists of bytes in Kraken's memory -/

theorem mapM_id_map_some {α : Type} (l : List α) : (l.map some).mapM id = some l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, ih]

theorem loadBytes_of_get {m : Mem 64} {a : BitVec 64} {l : List UInt8}
    (h : ∀ i (hi : i < l.length), m.get? (a + BitVec.ofNat 64 i) = some l[i]) :
    Mem.loadBytes m a l.length = some l := by
  unfold Mem.loadBytes
  have : (List.range l.length).map (fun i => m.get? (a + BitVec.ofNat 64 i)) = l.map some := by
    apply List.ext_getElem (by simp)
    intro i h1 _; simp at h1
    simp only [List.getElem_map, List.getElem_range]; exact h i h1
  rw [this, mapM_id_map_some]

theorem storeBytes_get? (m : Mem 64) (a : BitVec 64) (l : List UInt8) (hl : l.length ≤ 2 ^ 64)
    (x : BitVec 64) : (Mem.storeBytes m a l).get? x = (l[(x - a).toNat]?).or (m.get? x) := by
  simp only [Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, get?_At l a x hl]

theorem Heap.KMatches.bytesK_load {k : BitVec 8 → HeapCell} (hk : ∀ b, (k b).byte = b)
    {a : BitVec 64} {bs : List (BitVec 8)} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Heap.bytesK k a bs).KMatches m) :
    Mem.loadBytes m a bs.length = some (bs.map UInt8.ofBitVec) := by
  have := loadBytes_of_get (m := m) (a := a) (l := bs.map UInt8.ofBitVec) (fun i hi => by
    simp only [List.length_map] at hi
    rw [hm _ _ (Heap.bytesK_phys_at k a bs i hi hlen), hk]; simp)
  simpa using this

/-! ## Reading -/

theorem loadBytes_of_sat_K {k : BitVec 8 → HeapCell} (hk : ∀ b, (k b).byte = b)
    {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (h : m ⊨ pointsToBytesK k a bs ∗ F) :
    Mem.loadBytes m a bs.length = some (bs.map UInt8.ofBitVec) := by
  obtain ⟨hh, ⟨h₁, h₂, _, rfl, h1, _⟩, hm⟩ := h
  rw [pointsToBytesK_holds k a bs hlen] at h1; subst h1
  exact (Heap.KMatches.union_left hm).bytesK_load hk hlen

theorem sat_length {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) : bs.length ≤ 2 ^ 64 := by
  obtain ⟨_, ⟨_, _, _, _, h1, _⟩, _⟩ := h; exact pointsToBytes_length h1

/-- **Adequacy of `↦ₛ`.** `m ⊨ (a ↦ₛ bs) ∗ F` says that the bytes of `m` at `a, a+1, ...` are `bs`. -/
theorem loadBytes_of_sat {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) : Mem.loadBytes m a bs.length = some (bs.map UInt8.ofBitVec) := by
  have hl := sat_length h
  rw [pointsToBytes_eq] at h; exact loadBytes_of_sat_K (fun _ => rfl) hl h

/-- **Adequacy of `↦ᵣ`.** -/
theorem loadBytes_of_sat_ro {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Mem 64}
    (hl : bs.length ≤ 2 ^ 64) (h : m ⊨ (a ↦ᵣ bs) ∗ F) :
    Mem.loadBytes m a bs.length = some (bs.map UInt8.ofBitVec) := by
  rw [pointsToBytesRO_eq] at h; exact loadBytes_of_sat_K (fun _ => rfl) hl h

/-! ## Writing -/

/-- A store into read-write bytes: the cells take the new bytes, the frame `F` is kept. -/
theorem sat_store_bytes {a : BitVec 64} {bs bs' : List (BitVec 8)} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs'.length = bs.length) :
    Mem.storeBytes m a (bs'.map UInt8.ofBitVec) ⊨ (a ↦ₛ bs') ∗ F := by
  obtain ⟨hh, ⟨h₁, h₂, hd, rfl, h1, h2⟩, hm⟩ := h
  rw [pointsToBytes_holds] at h1; obtain ⟨hlen, rfl⟩ := h1
  have hlen' : bs'.length ≤ 2 ^ 64 := hl ▸ hlen
  have hout : ∀ x, (x - a).toNat < bs.length → h₂.phys x = none := by
    intro x hx
    have := hd.1 x
    simp only [Heap.bytesK, dif_pos hx] at this
    exact Heap.CellDisjoint.rw_left.mp this
  refine ⟨(Heap.bytesK .rw a bs').union h₂, ⟨_, _, ?_, rfl, pointsToBytes_holds.mpr ⟨hlen', rfl⟩, h2⟩, ?_⟩
  · refine ⟨fun x => ?_, fun x => Or.inl rfl⟩
    by_cases hx : (x - a).toNat < bs.length
    · right; left; exact hout x hx
    · left; exact Heap.bytesK_phys_none (by rw [hl]; exact hx)
  · intro x c hc
    rw [storeBytes_get? _ _ _ (by simp only [List.length_map]; exact hlen')]
    simp only [Heap.union_phys] at hc
    by_cases hx : (x - a).toNat < bs.length
    · have hx' : (x - a).toNat < bs'.length := by omega
      simp only [Heap.bytesK, dif_pos hx', Option.some_or, Option.some.injEq] at hc
      subst hc
      simp [List.getElem?_map, hx', HeapCell.byte]
    · rw [Heap.bytesK_phys_none (show ¬ (x - a).toNat < bs'.length by omega), Option.none_or] at hc
      have hnone : (bs'.map UInt8.ofBitVec)[(x - a).toNat]? = none := by
        rw [List.getElem?_map, List.getElem?_eq_none (by rw [hl]; omega)]; rfl
      rw [hnone, Option.none_or]
      apply hm x c
      simp only [Heap.union_phys, Heap.bytesK_phys_none hx, Option.none_or]; exact hc

/-! ## Owned regions -/

theorem memRegion_holds {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) {h : Heap} :
    (memRegion a n).holds h ↔ ∃ bs : List (BitVec 8), bs.length = n ∧ h = Heap.bytesK .rw a bs := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(List.range n).map (fun i => f (a + BitVec.ofNat 64 i)), by simp, ?_⟩
    apply Heap.ext
    · funext x
      simp only [regionHeap, Heap.bytesK, List.length_map, List.length_range]
      by_cases hx : InRegion a n x
      · rw [if_pos hx, dif_pos (show (x - a).toNat < n from hx)]
        have e : a + BitVec.ofNat 64 (x - a).toNat = x := by bv_omega
        simp only [List.getElem_map, List.getElem_range, e]
      · rw [if_neg hx, dif_neg (show ¬ (x - a).toNat < n from hx)]
    · rfl
  · rintro ⟨bs, rfl, rfl⟩
    refine ⟨fun x => bs[(x - a).toNat]?.getD 0, ?_⟩
    apply Heap.ext
    · funext x
      simp only [regionHeap, Heap.bytesK]
      by_cases hx : InRegion a bs.length x
      · rw [if_pos hx, dif_pos (show (x - a).toNat < bs.length from hx),
          List.getElem?_eq_getElem (show (x - a).toNat < bs.length from hx)]; rfl
      · rw [if_neg hx, dif_neg (show ¬ (x - a).toNat < bs.length from hx)]
    · rfl

theorem memRegion_eq_bytes {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) :
    memRegion a n = ∃∗ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  ext h
  rw [memRegion_holds hn]
  simp only [sepExists, pure_sepConj, pointsToBytes_holds]
  constructor
  · rintro ⟨bs, hl, rfl⟩; exact ⟨bs, hl, by omega, rfl⟩
  · rintro ⟨bs, hl, _, rfl⟩; exact ⟨bs, hl, rfl⟩

/-- Read-write bytes are an owned region of their length. -/
theorem pointsToBytes_memRegion (a : BitVec 64) (bs : List (BitVec 8)) : (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  have hl := pointsToBytes_length hh
  rw [memRegion_holds hl]
  exact ⟨bs, rfl, (pointsToBytes_holds.mp hh).2⟩

theorem sat_region_bytes {a : BitVec 64} {n : Nat} {F : SepProp} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (h : m ⊨ memRegion a n ∗ F) : ∃ bs : List (BitVec 8), bs.length = n ∧ m ⊨ (a ↦ₛ bs) ∗ F := by
  rw [memRegion_eq_bytes hn, sepExists_sepConj] at h
  obtain ⟨hh, ⟨bs, hb⟩, hm⟩ := h
  dsimp only at hb
  rw [sepConj_assoc, pure_sepConj] at hb
  exact ⟨bs, hb.1, hh, hb.2, hm⟩

/-! ## Cells by width -/

/-- The read-write cell of width `w` (ARM's `↦₈`, `↦₁₆`, `↦₃₂`, `↦₆₄`). -/
def ptsW : (w : Width) → BitVec 64 → w.type → SepProp
  | .W8, a, v => a ↦₈ v
  | .W16, a, v => a ↦₁₆ v
  | .W32, a, v => a ↦₃₂ v
  | .W64, a, v => a ↦₆₄ v

/-- The read-only cell of width `w` (ARM's `↦₈ᵣ`, `↦₁₆ᵣ`, `↦₃₂ᵣ`, `↦₆₄ᵣ`). -/
def ptsWRO : (w : Width) → BitVec 64 → w.type → SepProp
  | .W8, a, v => a ↦₈ᵣ v
  | .W16, a, v => a ↦₁₆ᵣ v
  | .W32, a, v => a ↦₃₂ᵣ v
  | .W64, a, v => a ↦₆₄ᵣ v

/-- The little-endian bytes of a value of width `w`, as Kraken's memory holds them. -/
def bytesW (w : Width) (v : w.type) : List (BitVec 8) :=
  (Int.toBytes w.bytes v.toInt).map UInt8.toBitVec

@[simp] theorem bytesW_length (w : Width) (v : w.type) : (bytesW w v).length = w.bytes := by
  simp [bytesW, Int.toBytes_length]

theorem bytesW_map (w : Width) (v : w.type) : (bytesW w v).map UInt8.ofBitVec = Int.toBytes w.bytes v.toInt := by
  simp [bytesW, List.map_map, Function.comp_def]

/-! ### The byte lemma: Kraken's little-endian bytes are ARM's `extractLsb'` bytes -/

theorem int_toBytes_natCast (n N : Nat) : Int.toBytes n (N : Int) = Nat.toBytes n N := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    simp only [Int.toBytes, Nat.toBytes]
    have h1 : (N : Int) / 256 = ((N / 256 : Nat) : Int) := by omega
    rw [h1, ih]
    congr 1

theorem toInt_take (n : Nat) (v : BitVec (8 * n)) : v.toInt.take (8 * n) = (v.toNat : Int) := by
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_bmod]
  have := @Int.bmod_emod (v.toNat : Int) (2 ^ (8 * n))
  push_cast at this
  rw [this]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast v.isLt)

theorem nat_toBytes_range (n N : Nat) :
    Nat.toBytes n N = (List.range n).map (fun i => (N / 256 ^ i % 256).toUInt8) := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [Nat.toBytes, ih, List.map_cons, List.map_map, Nat.take]
    congr 1
    · simp
    · apply List.map_congr_left; intro i _
      simp [Function.comp, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem toBytes_extract (n : Nat) (v : BitVec (8 * n)) :
    Int.toBytes n v.toInt = (List.range n).map (fun i => UInt8.ofBitVec (v.extractLsb' (8 * i) 8)) := by
  rw [← Int.toBytes_emod, toInt_take, int_toBytes_natCast, nat_toBytes_range]
  apply List.map_congr_left; intro i _
  apply UInt8.toNat_inj.mp
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem toBytes_extract' (n : Nat) (v : BitVec (8 * n)) :
    (Int.toBytes n v.toInt).map UInt8.toBitVec = (List.range n).map (fun i => v.extractLsb' (8 * i) 8) := by
  rw [toBytes_extract]; simp [List.map_map, Function.comp_def]

theorem bytesW_W8 (v : BitVec 8) : bytesW .W8 v = [v.extractLsb' 0 8] := by
  have h := toBytes_extract' 1 v
  simp only [Nat.reduceMul] at h
  simp only [bytesW, Width.bytes, Width.bits]; rw [h]; simp [List.range_succ]

theorem bytesW_W16 (v : BitVec 16) : bytesW .W16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8] := by
  have h := toBytes_extract' 2 v
  simp only [Nat.reduceMul] at h
  simp only [bytesW, Width.bytes, Width.bits]; rw [h]; simp [List.range_succ]

theorem bytesW_W32 (v : BitVec 32) :
    bytesW .W32 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8] := by
  have h := toBytes_extract' 4 v
  simp only [Nat.reduceMul] at h
  simp only [bytesW, Width.bytes, Width.bits]; rw [h]; simp [List.range_succ]

theorem bytesW_W64 (v : BitVec 64) :
    bytesW .W64 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
      v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8] := by
  have h := toBytes_extract' 8 v
  simp only [Nat.reduceMul] at h
  simp only [bytesW, Width.bytes, Width.bits]; rw [h]; simp [List.range_succ]

theorem ptsW_eq (w : Width) (a : BitVec 64) (v : w.type) : ptsW w a v = (a ↦ₛ bytesW w v) := by
  cases w
  · rw [bytesW_W8]; simp only [ptsW, pointsTo8_eq]; simp
  · rw [bytesW_W16]; exact pointsTo16_eq a v
  · rw [bytesW_W32]; exact pointsTo32_eq a v
  · rw [bytesW_W64]; exact pointsTo64_eq a v

theorem ptsWRO_eq (w : Width) (a : BitVec 64) (v : w.type) : ptsWRO w a v = (a ↦ᵣ bytesW w v) := by
  cases w
  · rw [bytesW_W8]; simp only [ptsWRO, pointsTo8RO_eq]; simp
  · rw [bytesW_W16]; exact pointsTo16RO_eq a v
  · rw [bytesW_W32]; exact pointsTo32RO_eq a v
  · rw [bytesW_W64]; exact pointsTo64RO_eq a v

/-! ## The memory facts of the WP layer -/

private theorem loadInt_of_bytesW {m : Mem 64} {a : BitVec 64} {w : Width} {v : w.type}
    (hl : Mem.loadBytes m a w.bytes = some ((bytesW w v).map UInt8.ofBitVec)) :
    ∃ i, Mem.loadInt m a w.bytes = some i ∧ BitVec.ofInt w.bits i = v := by
  refine ⟨Int.ofBytes ((bytesW w v).map UInt8.ofBitVec), by simp [Mem.loadInt, hl], ?_⟩
  rw [bytesW_map]
  exact BitVec.ofInt_ofBytes_toBytes w.bits w.bytes (by cases w <;> rfl) v

/-- A load through a read-write cell. -/
theorem MemRd.of_ptsW {P F : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (h : P ⊢ ptsW w a v ∗ F) : MemRd (Satisfies P) a w v := by
  intro m hm
  have hs := Satisfies.mono h hm
  rw [ptsW_eq] at hs
  have hl := loadBytes_of_sat hs
  rw [bytesW_length] at hl
  exact loadInt_of_bytesW hl

/-- A load through a read-only cell (a lent input). -/
theorem MemRd.of_ptsWRO {P F : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (h : P ⊢ ptsWRO w a v ∗ F) : MemRd (Satisfies P) a w v := by
  intro m hm
  have hs := Satisfies.mono h hm
  rw [ptsWRO_eq] at hs
  have hl := loadBytes_of_sat_ro (by simp; cases w <;> decide) hs
  rw [bytesW_length] at hl
  exact loadInt_of_bytesW hl

/-- A store through read-write bytes of the store's width: the cell takes the new value, `F` is kept. -/
theorem MemWr.of_bytes {P F : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {bs : List (BitVec 8)}
    (h : P ⊢ (a ↦ₛ bs) ∗ F) (hl : bs.length = w.bytes) :
    MemWr (Satisfies P) a w v (Satisfies (ptsW w a v ∗ F)) := by
  intro m hm
  have hs := Satisfies.mono h hm
  refine ⟨?_, ?_⟩
  · have hl' := loadBytes_of_sat hs; rw [hl] at hl'; simp [Mem.loadInt, hl']
  · rw [ptsW_eq]; unfold Mem.storeInt; rw [← bytesW_map]
    exact sat_store_bytes hs (by simp [hl])

/-- A store through a read-write cell of the same width. -/
theorem MemWr.of_ptsW {P F : SepProp} {a : BitVec 64} {w : Width} {v old : w.type}
    (h : P ⊢ ptsW w a old ∗ F) : MemWr (Satisfies P) a w v (Satisfies (ptsW w a v ∗ F)) := by
  rw [ptsW_eq] at h; exact MemWr.of_bytes h (bytesW_length w old)

/-- A store into owned bytes of the store's width. -/
theorem MemWr.of_region {P F : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (h : P ⊢ memRegion a w.bytes ∗ F) : MemWr (Satisfies P) a w v (Satisfies (ptsW w a v ∗ F)) := by
  intro m hm
  have hs := Satisfies.mono h hm
  obtain ⟨bs, hl, hs'⟩ := sat_region_bytes (by cases w <;> decide) hs
  exact MemWr.of_bytes (P := (a ↦ₛ bs) ∗ F) (entails_refl _) hl m hs'

/-! ## Kraken's own form -/

private theorem not_mem_both {m₁ m₂ : Mem 64} (hd : m₁.inter m₂ = ∅) {x : BitVec 64}
    (h1 : x ∈ m₁) (h2 : x ∈ m₂) : False := by
  have := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd x
  apply this
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩

private theorem mem_of_get? {m : Mem 64} {x : BitVec 64} {b : UInt8} (h : m.get? x = some b) : x ∈ m := by
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h]; rfl

theorem filter_getElem? (m : Mem 64) (p : BitVec 64 → Bool) (x : BitVec 64) :
    (m.filter (fun k _ => p k))[x]? = if p x then m[x]? else none := by
  simp only [Std.ExtHashMap.getElem?_filter']
  by_cases hp : p x <;> cases m[x]? <;> simp [hp, Option.filter]

/-- From Kraken's split (the bytes `bs` at `a`, the rest satisfying `F`) to one heap assertion. -/
theorem sat_join_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Mem 64}
    (hl : bs.length ≤ 2 ^ 64) (h : (Eq ((bs.map UInt8.ofBitVec).At a) ⋆ Satisfies F) m) :
    m ⊨ (a ↦ₛ bs) ∗ F := by
  obtain ⟨m₁, m₂, hu, hd, rfl, hF, hFh, hFm⟩ := h
  have hl' : (bs.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by simp; omega
  have hin : ∀ x, (x - a).toNat < bs.length → x ∈ (bs.map UInt8.ofBitVec).At a := by
    intro x hx
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, get?_At _ a x hl', List.getElem?_map,
      List.getElem?_eq_getElem hx]; rfl
  have hFout : ∀ x, (x - a).toNat < bs.length → hF.phys x = none := by
    intro x hx
    cases hc : hF.phys x with
    | none => rfl
    | some c => exact (not_mem_both hd (hin x hx) (mem_of_get? (hFm x c hc))).elim
  have hget : ∀ x, m.get? x = (m₂.get? x).or (((bs.map UInt8.ofBitVec).At a).get? x) := by
    intro x; rw [← hu]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  refine ⟨(Heap.bytesK .rw a bs).union hF, ⟨_, _, ⟨fun x => ?_, fun x => Or.inl rfl⟩, rfl,
    pointsToBytes_holds.mpr ⟨hl, rfl⟩, hFh⟩, ?_⟩
  · by_cases hx : (x - a).toNat < bs.length
    · right; left; exact hFout x hx
    · left; exact Heap.bytesK_phys_none hx
  · intro x c hc
    simp only [Heap.union_phys] at hc
    rw [hget x]
    by_cases hx : (x - a).toNat < bs.length
    · have hn2 : m₂.get? x = none := by
        rw [Std.ExtHashMap.get?_eq_getElem?]
        apply Std.ExtHashMap.getElem?_eq_none
        intro h2; exact not_mem_both hd (hin x hx) h2
      simp only [Heap.bytesK, dif_pos hx, Option.some_or, Option.some.injEq] at hc
      subst hc
      rw [hn2, Option.none_or, Std.ExtHashMap.get?_eq_getElem?, get?_At _ a x hl', List.getElem?_map,
        List.getElem?_eq_getElem hx]; rfl
    · rw [Heap.bytesK_phys_none hx, Option.none_or] at hc
      rw [hFm x c hc, Option.some_or]

/-- From one heap assertion to Kraken's split: the bytes `bs` at `a` apart, the rest satisfying `F`. -/
theorem sat_split_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) : (Eq ((bs.map UInt8.ofBitVec).At a) ⋆ Satisfies F) m := by
  have hlen := sat_length h
  have hload := loadBytes_of_sat h
  obtain ⟨hh, ⟨h₁, h₂, hd, rfl, h1, h2⟩, hm⟩ := h
  rw [pointsToBytes_holds] at h1; obtain ⟨_, rfl⟩ := h1
  have hl' : (bs.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by simp; omega
  let p : BitVec 64 → Bool := fun x => !decide ((x - a).toNat < bs.length)
  have hfilt : ∀ x, (m.filter (fun k _ => p k))[x]? = if p x then m[x]? else none :=
    fun x => filter_getElem? m p x
  have hout : ∀ x, (x - a).toNat < bs.length → h₂.phys x = none := by
    intro x hx
    have := hd.1 x
    simp only [Heap.bytesK, dif_pos hx] at this
    exact Heap.CellDisjoint.rw_left.mp this
  have hinm : ∀ x (hx : (x - a).toNat < bs.length), m[x]? = some (UInt8.ofBitVec bs[(x - a).toNat]) := by
    intro x hx
    have hp : ((Heap.bytesK .rw a bs).union h₂).phys x = some (.rw bs[(x - a).toNat]) := by
      simp only [Heap.union_phys, Heap.bytesK, dif_pos hx, Option.some_or]
    have := hm x _ hp
    rw [← Std.ExtHashMap.get?_eq_getElem?, this]; rfl
  refine ⟨(bs.map UInt8.ofBitVec).At a, m.filter (fun k _ => p k), ?_, ?_, rfl, h₂, h2, ?_⟩
  · apply Std.ExtHashMap.ext_getElem?; intro x
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, hfilt, get?_At _ a x hl']
    by_cases hx : (x - a).toNat < bs.length
    · have hp : p x = false := by simp only [p, hx, decide_true, Bool.not_true]
      rw [if_neg (by rw [hp]; decide), Option.none_or, List.getElem?_map, List.getElem?_eq_getElem hx,
        hinm x hx]; rfl
    · have : (bs.map UInt8.ofBitVec)[(x - a).toNat]? = none := by
        rw [List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl
      have hp : p x = true := by simp only [p, hx, decide_false, Bool.not_false]
      rw [if_pos hp, this, Option.or_none]
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro x hx
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, Std.ExtHashMap.mem_iff_isSome_getElem?,
      Std.ExtHashMap.mem_iff_isSome_getElem?, get?_At _ a x hl', hfilt] at hx
    by_cases hxa : (x - a).toNat < bs.length
    · have hp : p x = false := by simp only [p, hxa, decide_true, Bool.not_true]
      rw [if_neg (by rw [hp]; decide)] at hx; simp at hx
    · have : (bs.map UInt8.ofBitVec)[(x - a).toNat]? = none := by
        rw [List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl
      rw [this] at hx; simp at hx
  · intro x c hc
    have hx : ¬ (x - a).toNat < bs.length := by
      intro hx; rw [hout x hx] at hc; cases hc
    rw [Std.ExtHashMap.get?_eq_getElem?, hfilt]
    simp only [p, hx, decide_false, Bool.not_false, if_true]
    rw [← Std.ExtHashMap.get?_eq_getElem?]
    apply hm x c
    simp only [Heap.union_phys, Heap.bytesK_phys_none hx, Option.none_or, hc]

/-- Kraken's owned bytes beside the rest, as one heap assertion with an owned region. -/
theorem sat_join_owned {a : BitVec 64} {n : Nat} {F : SepProp} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (h : (Kraken.Stack.Owned n a ⋆ Satisfies F) m) : m ⊨ memRegion a n ∗ F := by
  obtain ⟨bs, hl, hs⟩ := Kraken.Stack.Owned.elim h
  have e : bs = (bs.map UInt8.toBitVec).map UInt8.ofBitVec := by simp [List.map_map, Function.comp_def]
  rw [e] at hs
  have := sat_join_bytes (by simp; omega) hs
  exact Satisfies.mono (sepConj_mono_left (by
    have := pointsToBytes_memRegion a (bs.map UInt8.toBitVec); simpa [hl] using this)) this

/-- An owned region apart from the rest, in Kraken's form. -/
theorem sat_split_region {a : BitVec 64} {n : Nat} {F : SepProp} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (h : m ⊨ memRegion a n ∗ F) : (Kraken.Stack.Owned n a ⋆ Satisfies F) m := by
  obtain ⟨bs, hl, hs⟩ := sat_region_bytes hn h
  exact Kraken.Stack.Owned.intro (sat_split_bytes hs) (by simp [hl])

/-- Kraken's return cell beside the rest, as one heap assertion with a 64-bit cell. -/
theorem sat_join_retCell {ra : Int64} {a : BitVec 64} {F : SepProp} {m : Mem 64}
    (h : (Kraken.X64.Stack.RetCell ra a ⋆ Satisfies F) m) : m ⊨ (a ↦₆₄ ra.toBitVec) ∗ F := by
  have e := bytesW_map .W64 ra.toBitVec
  have h' : (Eq (((bytesW .W64 ra.toBitVec).map UInt8.ofBitVec).At a) ⋆ Satisfies F) m := by
    rw [e]; exact h
  have := sat_join_bytes (by simp) h'
  rw [← ptsW_eq] at this; exact this

/-- A 64-bit cell apart from the rest, in Kraken's form (`RetCell`). -/
theorem sat_split_retCell {ra : Int64} {a : BitVec 64} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (a ↦₆₄ ra.toBitVec) ∗ F) : (Kraken.X64.Stack.RetCell ra a ⋆ Satisfies F) m := by
  have h' : m ⊨ ptsW .W64 a ra.toBitVec ∗ F := h
  rw [ptsW_eq] at h'
  have := sat_split_bytes h'
  rw [bytesW_map] at this; exact this

/-! ## The System V passages -/

/-- **Entry.** Kraken's System V entry memory with one heap assertion `P` for the rest becomes one heap
    assertion over the whole memory: the return cell, the reservation as an owned region, `P`. -/
theorem sysv_call_heap {d : Nat} {P : SepProp} {ra : Int64} {t : MachineData} (hd : d ≤ 2 ^ 64)
    (h : Kraken.X64.SysV.Call d (Satisfies P) ra t) :
    t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ P := by
  obtain ⟨_, _, hm⟩ := h
  apply sat_join_retCell
  exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => sat_join_owned hd hm') hm

/-- **Return.** One heap assertion with the two owned regions in front gives Kraken's `SysV.Ret` memory. -/
theorem sysv_ret_mem {d : Nat} {Q : SepProp} {r : BitVec 64} {m : Mem 64} (hd : d ≤ 2 ^ 64)
    (h : m ⊨ memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 d) d ∗ Q) :
    (Kraken.Stack.Owned 8 r ⋆ (Kraken.X64.Stack.Reserve d r ⋆ Satisfies Q)) m :=
  Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h)
    (sat_split_region (by decide) h)

/-- The return cell is an owned region of 8 bytes. -/
theorem pointsTo64_memRegion (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  have h := pointsToBytes_memRegion a (bytesW .W64 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

end X86WP.Heap
