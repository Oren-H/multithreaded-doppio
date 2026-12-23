import ConLecheX86.Prove.F11.RoomRegain
import X86WP.Heap.Bytes

open Kraken.X64

namespace X86WP.Heap

open SepProp Lend

/-- **A run of read-only bytes is a room of its length.** The heap of `a ↦ᵣ bs` is `Heap.bytesK .ro a bs`,
which is `roomHeap a bs.length` with the read-only cell of each byte of `bs`. -/
theorem roomBytes_of_bytesRO (a : BitVec 64) (bs : List (BitVec 8)) (hb : bs.length ≤ 2 ^ 64) :
    pointsToBytesRO a bs ⊢ RoomBytes a bs.length := by
  intro h hh
  rw [pointsToBytesRO_holds hb] at hh
  refine ⟨fun x => if hlt : (x - a).toNat < bs.length then HeapCell.ro bs[(x - a).toNat]
    else HeapCell.ro 0, ?_⟩
  rw [hh]
  apply Heap.ext
  · funext x
    simp only [roomHeap_phys, Heap.bytesK]
    by_cases hx : InRegion a bs.length x
    · have hx' : (x - a).toNat < bs.length := hx
      simp only [dif_pos hx', if_pos hx]
    · have hx' : ¬ (x - a).toNat < bs.length := hx
      simp only [dif_neg hx', if_neg hx]
  · funext x; rfl

/-- A read-only 64-bit word is a room of eight bytes. -/
theorem roomBytes_of_word64RO (a : BitVec 64) (v : BitVec 64) : pointsTo64RO a v ⊢ RoomBytes a 8 := by
  have h := roomBytes_of_bytesRO a (unpack64 v) (by rw [unpack64_length]; decide)
  rw [← pointsTo64RO_eq_pointsToBytesRO] at h
  exact h

/-- **A read-only word list is a room of its span**: what a callee that gives a header back read-only
promises about the room it was lent. -/
theorem roomBytes_of_words64RO (a : BitVec 64) (ws : List (BitVec 64)) (hw : 8 * ws.length ≤ 2 ^ 64) :
    pointsToWords64RO a ws ⊢ RoomBytes a (8 * ws.length) := by
  revert a hw
  induction ws with
  | nil =>
    intro a _
    show pointsToWords64RO a [] ⊢ RoomBytes a 0
    rw [pointsToWords64RO_nil, roomBytes_zero]
    exact Entails.refl _
  | cons w ws ih =>
    intro a hw
    simp only [List.length_cons] at hw
    have hlen : 8 * (w :: ws).length = 8 + 8 * ws.length := by
      simp only [List.length_cons]; omega
    rw [pointsToWords64RO_cons, hlen, roomBytes_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (roomBytes_of_word64RO a w) (ih (a + 8#64) (by omega))

end X86WP.Heap
