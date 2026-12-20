module

public import Leap.Start.Os
public import Kraken.SeparationMem
import all Kraken.Mem
import all Kraken.Separation

/-!
# The memory, byte by byte

The proof of the start code keeps what it knows of Kraken's data memory as facts about single addresses (`Cell`:
eight bytes are mapped; `HasAt`: these bytes are at this address), which survive a store elsewhere, a new mapping
and a call. Kraken's rules for a load and a store want the memory split in two (`m =⋆ Eq (bs.At a) ⋆ R`); `focus`
gives that split from the bytes at an address. A routine of `os.s` returns on the memory the kernel left:
`retAddr_agree` and the two lemmas after it say that the return address a call has pushed is still the one read
there, when the kernel's part has left the eight bytes of the return cell alone.
-/

@[expose] public section

namespace ConLecheX86.Start

open Std Std.ExtHashMap

/-- The bytes `bs` are at `a` in `m`. -/
def HasAt (m : DataMem) (a : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), m[a + BitVec.ofNat 64 i]? = some bs[i]

/-- The eight bytes at `a` are mapped in `m`. -/
def Cell (m : DataMem) (a : BitVec 64) : Prop :=
  ∀ i, i < 8 → (a + BitVec.ofNat 64 i) ∈ m

/-- The part of `m` outside the `n` bytes at `a`. -/
def without (m : DataMem) (a : BitVec 64) (n : Nat) : DataMem :=
  m.filter fun k _ => decide (¬ (k - a).toNat < n)

theorem getElem?_without {m : DataMem} {a : BitVec 64} {n : Nat} {k : BitVec 64} (h : ¬ (k - a).toNat < n) :
    (without m a n)[k]? = m[k]? := by
  rw [without, getElem?_filter']
  have hd : decide (¬ (k - a).toNat < n) = true := decide_eq_true h
  generalize m[k]? = o
  cases o <;> simp only [Option.filter, hd, ite_true]

theorem getElem?_without_in {m : DataMem} {a : BitVec 64} {n : Nat} {k : BitVec 64} (h : (k - a).toNat < n) :
    (without m a n)[k]? = none := by
  rw [without, getElem?_filter']
  have hd : decide (¬ (k - a).toNat < n) = false := decide_eq_false (fun hn => hn h)
  generalize m[k]? = o
  cases o <;> simp only [Option.filter, hd, Bool.false_eq_true, ite_false]

theorem sub_add_ofNat {a : BitVec 64} {i : Nat} (hi : i < 2 ^ 64) : (a + BitVec.ofNat 64 i - a).toNat = i := by
  have : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem eq_add_of_sub (a k : BitVec 64) : k = a + BitVec.ofNat 64 (k - a).toNat := by
  have h : BitVec.ofNat 64 (k - a).toNat = k - a := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
  rw [h, BitVec.add_comm, BitVec.sub_add_cancel]

theorem mem_At_iff_sub {bs : List UInt8} {a k : BitVec 64} (hl : bs.length ≤ 2 ^ 64) :
    k ∈ bs.At a ↔ (k - a).toNat < bs.length := by
  rw [mem_At_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [sub_add_ofNat (by omega)]
    exact hi
  · intro h
    exact ⟨_, h, eq_add_of_sub a k⟩

/-- **The split Kraken's load and store rules want**: the bytes at `a`, and the rest. -/
theorem focus {m : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HasAt m a bs) (hl : bs.length ≤ 2 ^ 64) :
    m =⋆ Eq (bs.At a) ⋆ Eq (without m a bs.length) := by
  refine ⟨bs.At a, without m a bs.length, ?_, ?_, rfl, rfl⟩
  · apply ExtHashMap.ext_getElem?
    intro k
    rw [union_eq, getElem?_union]
    by_cases hk : (k - a).toNat < bs.length
    · rw [getElem?_without_in hk, Option.none_or, get?_At bs a k hl, List.getElem?_eq_getElem hk]
      have := h _ hk
      rw [← eq_add_of_sub a k] at this
      exact this.symm
    · rw [getElem?_without hk]
      have : (bs.At a)[k]? = none := getElem?_eq_none (fun hm => hk ((mem_At_iff_sub hl).mp hm))
      rw [this, Option.or_none]
  · apply eq_empty_iff_forall_not_mem.mpr
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have h1 := (mem_At_iff_sub hl).mp hk.1
    have h2 : (without m a bs.length)[k]? = none := getElem?_without_in h1
    exact absurd hk.2 (by rw [mem_iff_isSome_getElem?, h2]; simp)

/-- Eight mapped bytes are some eight bytes. -/
theorem Cell.has {m : DataMem} {a : BitVec 64} (h : Cell m a) :
    ∃ bs : List UInt8, bs.length = 8 ∧ HasAt m a bs := by
  refine ⟨List.ofFn fun i : Fin 8 => (m[a + BitVec.ofNat 64 i.val]?).getD 0, by simp, ?_⟩
  intro i hi
  have hi8 : i < 8 := by simpa using hi
  have hm := h i hi8
  rw [mem_iff_isSome_getElem?] at hm
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
  simp only [List.getElem_ofFn, hx, Option.getD_some]

/-- The split at the eight mapped bytes at `a`. -/
theorem Cell.focus {m : DataMem} {a : BitVec 64} (h : Cell m a) :
    ∃ bs : List UInt8, bs.length = 8 ∧ (m =⋆ Eq (bs.At a) ⋆ Eq (without m a 8)) := by
  obtain ⟨bs, hl, hb⟩ := h.has
  exact ⟨bs, hl, hl ▸ ConLecheX86.Start.focus hb (by omega)⟩

theorem mem_storeBytes {m : DataMem} {a k : BitVec 64} {bs : List UInt8} (h : k ∈ m) :
    k ∈ Mem.storeBytes m a bs := by
  rw [Mem.storeBytes, union_eq, mem_union_iff]
  exact Or.inl h

theorem mem_storeInt {m : DataMem} {a k : BitVec 64} {n : Nat} {v : Int} (h : k ∈ m) :
    k ∈ Mem.storeInt m a n v := mem_storeBytes h

/-- A store of bytes leaves every byte outside them. -/
theorem getElem?_storeBytes_out {m : DataMem} {a k : BitVec 64} {bs : List UInt8} (hl : bs.length ≤ 2 ^ 64)
    (h : ¬ (k - a).toNat < bs.length) : (Mem.storeBytes m a bs)[k]? = m[k]? := by
  rw [Mem.storeBytes, union_eq, getElem?_union]
  have : (bs.At a)[k]? = none := getElem?_eq_none (fun hm => h ((mem_At_iff_sub hl).mp hm))
  rw [this, Option.none_or]

/-- A store of bytes puts them there. -/
theorem getElem?_storeBytes_in {m : DataMem} {a : BitVec 64} {bs : List UInt8} (hl : bs.length ≤ 2 ^ 64)
    {i : Nat} (h : i < bs.length) : (Mem.storeBytes m a bs)[a + BitVec.ofNat 64 i]? = some bs[i] := by
  rw [Mem.storeBytes, union_eq, getElem?_union]
  have := get?_At_idx bs a i (by omega) hl
  rw [get?_eq_getElem?, List.getElem?_eq_getElem h] at this
  rw [this, Option.some_or]

theorem getElem?_storeInt_out {m : DataMem} {a k : BitVec 64} {n : Nat} {v : Int} (hn : n ≤ 2 ^ 64)
    (h : ¬ (k - a).toNat < n) : (Mem.storeInt m a n v)[k]? = m[k]? :=
  getElem?_storeBytes_out (by rw [Int.toBytes_length]; exact hn) (by rw [Int.toBytes_length]; exact h)

theorem Cell.storeBytes {m : DataMem} {a b : BitVec 64} {bs : List UInt8} (h : Cell m a) :
    Cell (Mem.storeBytes m b bs) a := fun i hi => mem_storeBytes (h i hi)

theorem Cell.storeInt {m : DataMem} {a b : BitVec 64} {n : Nat} {v : Int} (h : Cell m a) :
    Cell (Mem.storeInt m b n v) a := fun i hi => mem_storeInt (h i hi)

/-- **The return address a call has pushed is the one the return reads.** -/
theorem retAddr_storeInt {m : DataMem} {a : BitVec 64} (h : Cell m a) (ra : Int64) :
    ∃ v : Int, Mem.loadInt (Mem.storeInt m a 8 ra.toBitVec.toInt) a 8 = some v ∧
      ra = Int64.ofBitVec (BitVec.ofInt 64 v) := by
  obtain ⟨bs, hl, hs⟩ := h.focus
  have hst := Mem.storeInt_sep a 8 bs _ m ⟨hs, hl⟩ ra.toBitVec.toInt
  refine ⟨_, Mem.loadInt_sep _ a 8 _ _ hst (Int.toBytes_length _ _) (by decide), ?_⟩
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]

/-- A load reads the bytes at its address alone. -/
theorem loadInt_congr {m m' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m'[a + BitVec.ofNat 64 i]? = m[a + BitVec.ofNat 64 i]?) :
    Mem.loadInt m' a n = Mem.loadInt m a n := by
  have e : (List.range n).map (fun i => m'.get? (a + BitVec.ofNat 64 i)) =
      (List.range n).map (fun i => m.get? (a + BitVec.ofNat 64 i)) := by
    apply List.map_congr_left
    intro i hi
    rw [get?_eq_getElem?, get?_eq_getElem?]
    exact h i (List.mem_range.mp hi)
  unfold Mem.loadInt Mem.loadBytes
  rw [e]

/-- **The return address a call has pushed is the one the return reads, in any memory that has the eight bytes of
the return cell as the push left them**: a routine of `os.s` returns after the kernel's part, on the memory the
kernel left. -/
theorem retAddr_agree {m m' : DataMem} {a : BitVec 64} (ra : Int64) (h : Cell m a)
    (hag : ∀ i, i < 8 →
      m'[a + BitVec.ofNat 64 i]? = (Mem.storeInt m a 8 ra.toBitVec.toInt)[a + BitVec.ofNat 64 i]?) :
    ∃ v : Int, Mem.loadInt m' a 8 = some v ∧ ra = Int64.ofBitVec (BitVec.ofInt 64 v) := by
  rw [loadInt_congr hag]
  exact retAddr_storeInt h ra

/-- The return address after a store of bytes none of which is a byte of the return cell. -/
theorem retAddr_out {m : DataMem} {a b : BitVec 64} {bs : List UInt8} (ra : Int64) (h : Cell m a)
    (hl : bs.length ≤ 2 ^ 64) (hout : ∀ i, i < 8 → ¬ (a + BitVec.ofNat 64 i - b).toNat < bs.length) :
    ∃ v : Int, Mem.loadInt (Mem.storeBytes (Mem.storeInt m a 8 ra.toBitVec.toInt) b bs) a 8 = some v ∧
      ra = Int64.ofBitVec (BitVec.ofInt 64 v) :=
  retAddr_agree ra h fun i hi => getElem?_storeBytes_out hl (hout i hi)

/-- The return address after a store of bytes that were not mapped. -/
theorem retAddr_fresh {m : DataMem} {a p : BitVec 64} {bs : List UInt8} (ra : Int64) (h : Cell m a)
    (hl : bs.length ≤ 2 ^ 64)
    (hfr : ∀ i, i < bs.length → (p + BitVec.ofNat 64 i) ∉ Mem.storeInt m a 8 ra.toBitVec.toInt) :
    ∃ v : Int, Mem.loadInt (Mem.storeBytes (Mem.storeInt m a 8 ra.toBitVec.toInt) p bs) a 8 = some v ∧
      ra = Int64.ofBitVec (BitVec.ofInt 64 v) :=
  retAddr_out ra h hl fun i hi hlt =>
    hfr _ hlt (by rw [← eq_add_of_sub]; exact mem_storeInt (h i hi))

/-- A byte of the eight below `a` is none of the bytes at `a`. -/
theorem cell_not_at {a : BitVec 64} {i n : Nat} (hi : i < 8) (hn : n ≤ 2 ^ 63) :
    ¬ (a - 8#64 + BitVec.ofNat 64 i - a).toNat < n := by
  bv_omega

end ConLecheX86.Start
