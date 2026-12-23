module

public import X86WP.Heap.Extra
public import X86WP.Core
import all Kraken.Mem

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

/-- The little-endian value of a byte list, at width `w` (Kraken's load: `BitVec.ofInt` of `Int.ofBytes`). -/
def wordOfBytes (w : Width) (bs : List (BitVec 8)) : w.type :=
  BitVec.ofInt w.bits (Int.ofBytes (bs.map UInt8.ofBitVec))

def replaceWindow (bs : List (BitVec 8)) (off n : Nat) (ys : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ ys ++ bs.drop (off + n)

theorem wordOfBytes_bytesW (w : Width) (v : w.type) : wordOfBytes w (bytesW w v) = v := by
  unfold wordOfBytes; rw [bytesW_map]
  exact BitVec.ofInt_ofBytes_toBytes w.bits w.bytes (by cases w <;> rfl) v

/-- A byte list is its first `off` bytes, a window of `n` bytes, and the rest. -/
theorem pointsToBytes_window (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (a ↦ₛ bs) = ((a + BitVec.ofNat 64 off) ↦ₛ ((bs.drop off).take n)) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 off + BitVec.ofNat 64 n) ↦ₛ bs.drop (off + n))) := by
  have e1 : bs = bs.take off ++ ((bs.drop off).take n ++ bs.drop (off + n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [e1]
  rw [pointsToBytes_append, pointsToBytes_append]
  have l1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have l2 : ((bs.drop off).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  rw [l1, l2, sepConj_left_comm]

theorem pointsToBytesRO_window (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (a ↦ᵣ bs) = ((a + BitVec.ofNat 64 off) ↦ᵣ ((bs.drop off).take n)) ∗
      ((a ↦ᵣ bs.take off) ∗ ((a + BitVec.ofNat 64 off + BitVec.ofNat 64 n) ↦ᵣ bs.drop (off + n))) := by
  have e1 : bs = bs.take off ++ ((bs.drop off).take n ++ bs.drop (off + n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [e1]
  rw [pointsToBytesRO_append, pointsToBytesRO_append]
  have l1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have l2 : ((bs.drop off).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  rw [l1, l2, sepConj_left_comm]

private theorem loadInt_of_window {m : Mem 64} {a : BitVec 64} {w : Width} {ws : List (BitVec 8)}
    (hl : ws.length = w.bytes) (hload : Mem.loadBytes m a ws.length = some (ws.map UInt8.ofBitVec)) :
    ∃ i, Mem.loadInt m a w.bytes = some i ∧ BitVec.ofInt w.bits i = wordOfBytes w ws := by
  rw [hl] at hload
  exact ⟨_, by simp [Mem.loadInt, hload], rfl⟩

/-- **A load at any offset inside read-write bytes.** -/
theorem MemRd.of_bytes_at {P F : SepProp} {a : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦ₛ bs) ∗ F) (hoff : off + w.bytes ≤ bs.length) :
    MemRd (Satisfies P) (a + BitVec.ofNat 64 off) w (wordOfBytes w ((bs.drop off).take w.bytes)) := by
  intro m hm
  have hs := Satisfies.mono h hm
  rw [pointsToBytes_window a bs off w.bytes hoff, sepConj_assoc] at hs
  have hl : ((bs.drop off).take w.bytes).length = w.bytes := by
    rw [List.length_take, List.length_drop]; omega
  exact loadInt_of_window hl (loadBytes_of_sat hs)

/-- **A load at any offset inside read-only (lent) bytes.** -/
theorem MemRd.of_bytesRO_at {P F : SepProp} {a : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦ᵣ bs) ∗ F) (hoff : off + w.bytes ≤ bs.length) :
    MemRd (Satisfies P) (a + BitVec.ofNat 64 off) w (wordOfBytes w ((bs.drop off).take w.bytes)) := by
  intro m hm
  have hs := Satisfies.mono h hm
  rw [pointsToBytesRO_window a bs off w.bytes hoff, sepConj_assoc] at hs
  have hl : ((bs.drop off).take w.bytes).length = w.bytes := by
    rw [List.length_take, List.length_drop]; omega
  exact loadInt_of_window hl (loadBytes_of_sat_ro (by rw [hl]; cases w <;> decide) hs)

/-- **A store at any offset inside read-write bytes**: the window takes the value's bytes, the rest of the list and
the frame are kept. -/
theorem MemWr.of_bytes_at {P F : SepProp} {a : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width}
    {v : w.type} (h : P ⊢ (a ↦ₛ bs) ∗ F) (hoff : off + w.bytes ≤ bs.length) :
    MemWr (Satisfies P) (a + BitVec.ofNat 64 off) w v
      (Satisfies ((a ↦ₛ replaceWindow bs off w.bytes (bytesW w v)) ∗ F)) := by
  have hw : MemWr (Satisfies P) (a + BitVec.ofNat 64 off) w v
      (Satisfies (ptsW w (a + BitVec.ofNat 64 off) v ∗
        (((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 off + BitVec.ofNat 64 w.bytes) ↦ₛ bs.drop (off + w.bytes))) ∗ F))) := by
    apply MemWr.of_bytes (bs := (bs.drop off).take w.bytes)
    · rw [← sepConj_assoc, ← pointsToBytes_window a bs off w.bytes hoff]; exact h
    · rw [List.length_take, List.length_drop]; omega
  intro m hm
  obtain ⟨h1, h2⟩ := hw m hm
  refine ⟨h1, ?_⟩
  have hlen : (bs.take off).length = off := by rw [List.length_take]; omega
  have e : (a ↦ₛ replaceWindow bs off w.bytes (bytesW w v)) =
      ((a + BitVec.ofNat 64 off) ↦ₛ bytesW w v) ∗
        ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 off + BitVec.ofNat 64 w.bytes) ↦ₛ bs.drop (off + w.bytes))) := by
    unfold replaceWindow
    rw [List.append_assoc, pointsToBytes_append, pointsToBytes_append, hlen, bytesW_length, sepConj_left_comm]
  rw [e, sepConj_assoc, ← ptsW_eq]; exact h2

/-- **A narrow load inside a 64-bit cell** (`movzbl 24(%rax)` on `(q + 24) ↦₆₄ w`, offsets 0..7). -/
theorem MemRd.of_pts64_at {P F : SepProp} {a v : BitVec 64} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄ v) ∗ F) (hoff : off + w.bytes ≤ 8) :
    MemRd (Satisfies P) (a + BitVec.ofNat 64 off) w
      (wordOfBytes w (((bytesW .W64 v).drop off).take w.bytes)) := by
  have h' : P ⊢ (a ↦ₛ bytesW .W64 v) ∗ F := by rw [← ptsW_eq]; exact h
  exact MemRd.of_bytes_at h' (by simpa using hoff)

/-- **A narrow load inside a read-only 64-bit cell** (a lent word). -/
theorem MemRd.of_pts64RO_at {P F : SepProp} {a v : BitVec 64} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄ᵣ v) ∗ F) (hoff : off + w.bytes ≤ 8) :
    MemRd (Satisfies P) (a + BitVec.ofNat 64 off) w
      (wordOfBytes w (((bytesW .W64 v).drop off).take w.bytes)) := by
  have h' : P ⊢ (a ↦ᵣ bytesW .W64 v) ∗ F := by rw [← ptsWRO_eq]; exact h
  exact MemRd.of_bytesRO_at h' (by simpa using hoff)

/-- **Opening an owned region into its (unknown) bytes** before a load from never-written bytes: the region
`memRegion a n` is some byte list of length `n`; prove the fragment for every such list (then `MemRd.of_bytes_at`
reads it). -/
theorem wpS_open_region [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {a : BitVec 64} {n : Nat} {F : SepProp} (hn : n ≤ 2 ^ 64)
    (h : ∀ bs : List (BitVec 8), bs.length = n → wpS p Q E s (Satisfies ((a ↦ₛ bs) ∗ F))) :
    wpS p Q E s (Satisfies (memRegion a n ∗ F)) := by
  intro m hm
  obtain ⟨bs, hl, hs⟩ := sat_region_bytes hn hm
  exact h bs hl m hs

end X86WP.Heap
