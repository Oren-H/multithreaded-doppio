module

public import X86WP.Heap.Bridge
public import X86WP.OperandAvx
import all Kraken.Mem

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

/-- The vector of `n` bits whose bytes, least significant first, are `bs`: the value a load of the bytes `bs`
gives (`Mem.loadInt`, then `BitVec.ofInt`). -/
def vecOfBytes (n : Nat) (bs : List (BitVec 8)) : BitVec n :=
  BitVec.ofInt n (Int.ofBytes (bs.map UInt8.ofBitVec))

/-! ## The bytes of `vecOfBytes` -/

/-! ## Loads -/

private theorem mapM_id_eq {α : Type} : ∀ (xs : List (Option α)) (l : List α), xs.mapM id = some l →
    xs = l.map some
  | [], l, h => by simp at h; subst h; rfl
  | x :: xs, l, h => by
    rw [List.mapM_cons] at h
    cases x with
    | none => simp at h
    | some a =>
      cases hx : xs.mapM id with
      | none => simp [hx] at h
      | some l' =>
        simp only [id, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [mapM_id_eq xs l' hx]

/-- The bytes of a load inside the loaded range. -/
private theorem get?_of_loadBytes {m : Mem 64} {a : BitVec 64} {n : Nat} {l : List UInt8}
    (h : Mem.loadBytes m a n = some l) (i : Nat) (hi : i < n) :
    ∃ hl : i < l.length, m.get? (a + BitVec.ofNat 64 i) = some l[i] := by
  unfold Mem.loadBytes at h
  have he := mapM_id_eq _ _ h
  have hlen : l.length = n := by
    have := congrArg List.length he; simp at this; omega
  refine ⟨by omega, ?_⟩
  have := congrArg (fun xs => xs[i]?) he
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at this
  rw [List.getElem?_eq_getElem (by omega : i < l.length)] at this
  simpa using this

/-- A load of `k` bytes at offset `off` inside a loaded range of `n` bytes. -/
theorem loadBytes_sub {m : Mem 64} {a : BitVec 64} {n off k : Nat} {l : List UInt8}
    (h : Mem.loadBytes m a n = some l) (hk : off + k ≤ n) :
    Mem.loadBytes m (a + BitVec.ofNat 64 off) k = some ((l.drop off).take k) := by
  have hlen : l.length = n := by
    unfold Mem.loadBytes at h
    have := congrArg List.length (mapM_id_eq _ _ h); simp at this; omega
  have hk' : ((l.drop off).take k).length = k := by simp; omega
  have := Heap.loadBytes_of_get (m := m) (a := a + BitVec.ofNat 64 off) (l := (l.drop off).take k)
    (fun i hi => by
      rw [hk'] at hi
      obtain ⟨hl, hg⟩ := get?_of_loadBytes h (off + i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hg]
      simp [List.getElem_take, List.getElem_drop])
  rwa [hk'] at this

/-- A load of the bytes of a read-write cell. -/
@[xside] theorem MemRdA.of_bytes {P F : SepProp} {a : BitVec 64} {w : AvxWidth} {bs : List (BitVec 8)}
    (h : P ⊢ (a ↦ₛ bs) ∗ F) (hl : bs.length = w.bytes) :
    MemRdA (Satisfies P) a w (vecOfBytes w.bits bs) := by
  intro m hm
  have hb := loadBytes_of_sat (Satisfies.mono h hm)
  rw [hl] at hb
  exact ⟨_, by simp [Mem.loadInt, hb], rfl⟩

/-- A load of the bytes of a read-only cell (a lent input). -/
@[xside] theorem MemRdA.of_bytesRO {P F : SepProp} {a : BitVec 64} {w : AvxWidth} {bs : List (BitVec 8)}
    (h : P ⊢ (a ↦ᵣ bs) ∗ F) (hl : bs.length = w.bytes) :
    MemRdA (Satisfies P) a w (vecOfBytes w.bits bs) := by
  intro m hm
  have hb := loadBytes_of_sat_ro (by rw [hl]; cases w <;> decide) (Satisfies.mono h hm)
  rw [hl] at hb
  exact ⟨_, by simp [Mem.loadInt, hb], rfl⟩

/-- A load of `w.bytes` bytes at offset `off` inside a read-write cell. -/
@[xside] theorem MemRdA.of_bytes_at {P F : SepProp} {base a : BitVec 64} {off : Nat} {w : AvxWidth}
    {bs : List (BitVec 8)} (h : P ⊢ (base ↦ₛ bs) ∗ F) (ha : a = base + BitVec.ofNat 64 off)
    (hk : off + w.bytes ≤ bs.length) :
    MemRdA (Satisfies P) a w (vecOfBytes w.bits ((bs.drop off).take w.bytes)) := by
  intro m hm
  have hb := loadBytes_sub (loadBytes_of_sat (Satisfies.mono h hm)) hk
  rw [← ha] at hb
  exact ⟨_, by simp [Mem.loadInt, hb, List.map_take, List.map_drop], rfl⟩

/-- A load of `w.bytes` bytes at offset `off` inside a read-only cell (the haystack of the byte search). -/
@[xside] theorem MemRdA.of_bytesRO_at {P F : SepProp} {base a : BitVec 64} {off : Nat} {w : AvxWidth}
    {bs : List (BitVec 8)} (h : P ⊢ (base ↦ᵣ bs) ∗ F) (ha : a = base + BitVec.ofNat 64 off)
    (hk : off + w.bytes ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    MemRdA (Satisfies P) a w (vecOfBytes w.bits ((bs.drop off).take w.bytes)) := by
  intro m hm
  have hb := loadBytes_sub (loadBytes_of_sat_ro hlen (Satisfies.mono h hm)) hk
  rw [← ha] at hb
  exact ⟨_, by simp [Mem.loadInt, hb, List.map_take, List.map_drop], rfl⟩

/-! ## Stores -/

/-- The bytes of a vector, least significant first (the bytes a store of `v` writes). -/
def bytesA (w : AvxWidth) (v : w.type) : List (BitVec 8) :=
  (Int.toBytes w.bytes v.toInt).map UInt8.toBitVec

theorem bytesA_map (w : AvxWidth) (v : w.type) :
    (bytesA w v).map UInt8.ofBitVec = Int.toBytes w.bytes v.toInt := by
  simp [bytesA, List.map_map, Function.comp_def]

@[simp] theorem bytesA_length (w : AvxWidth) (v : w.type) : (bytesA w v).length = w.bytes := by
  simp [bytesA, Int.toBytes_length]

/-- A store of `w.bytes` bytes into a read-write cell of that size: the cell takes the bytes of `v`. -/
@[xside] theorem MemWrA.of_bytes {P F : SepProp} {a : BitVec 64} {w : AvxWidth} {v : w.type}
    {bs : List (BitVec 8)} (h : P ⊢ (a ↦ₛ bs) ∗ F) (hl : bs.length = w.bytes) :
    MemWrA (Satisfies P) a w v (Satisfies ((a ↦ₛ bytesA w v) ∗ F)) := by
  intro m hm
  have hs := Satisfies.mono h hm
  refine ⟨?_, ?_⟩
  · have hl' := loadBytes_of_sat hs; rw [hl] at hl'; simp [Mem.loadInt, hl']
  · unfold Mem.storeInt; rw [← bytesA_map]
    exact sat_store_bytes hs (by simp [hl])

/-- A store of `w.bytes` bytes into owned bytes of that size. -/
@[xside] theorem MemWrA.of_region {P F : SepProp} {a : BitVec 64} {w : AvxWidth} {v : w.type}
    (h : P ⊢ memRegion a w.bytes ∗ F) :
    MemWrA (Satisfies P) a w v (Satisfies ((a ↦ₛ bytesA w v) ∗ F)) := by
  intro m hm
  have hs := Satisfies.mono h hm
  obtain ⟨bs, hl, hs'⟩ := sat_region_bytes (by cases w <;> decide) hs
  exact MemWrA.of_bytes (P := (a ↦ₛ bs) ∗ F) (entails_refl _) hl m hs'

end X86WP.Heap
