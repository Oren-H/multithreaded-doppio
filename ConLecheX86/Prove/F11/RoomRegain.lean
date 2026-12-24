import X86WP.Heap.Lend
import X86WP.Heap.Extra

open Kraken.X64

namespace X86WP.Heap

open SepProp Lend

/-- The partial heap holding every byte of `[base, base + len)` with the cells of `g`, owned or read-only
(`HeapCell` has no other kind), and nothing else. -/
def roomHeap (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) : Heap where
  phys a := if InRegion base len a then some (g a) else none
  mapped _ := false

/-- **What a callee can promise about a room it spent**: every byte of `[base, base + len)` is there, each cell
owned or read-only, and nothing else. `memRegion` is the special case where every cell is owned. -/
def RoomBytes (base : BitVec 64) (len : Nat) : SepProp :=
  ∃∗ g : BitVec 64 → HeapCell, exactly (roomHeap base len g)

@[simp] theorem roomHeap_phys (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) (a : BitVec 64) :
    (roomHeap base len g).phys a = if InRegion base len a then some (g a) else none := rfl

@[simp] theorem roomHeap_mapped (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) (a : BitVec 64) :
    (roomHeap base len g).mapped a = false := rfl

/-- Owned bytes are room bytes. -/
theorem memRegion_entails_roomBytes (base : BitVec 64) (len : Nat) :
    memRegion base len ⊢ RoomBytes base len := by
  rintro h ⟨f, hf⟩
  exact ⟨fun a => .rw (f a), by rw [hf]; rfl⟩

/-! ## Splitting and joining rooms -/

theorem roomHeap_disjoint {a : BitVec 64} {i j : Nat} (hij : i + j ≤ 2 ^ 64)
    (f g : BitVec 64 → HeapCell) :
    (roomHeap a i f).Disjoint (roomHeap (a + BitVec.ofNat 64 i) j g) := by
  refine ⟨fun x => ?_, fun x => Or.inl rfl⟩
  by_cases hx : InRegion a i x
  · right; left
    have hy : ¬ InRegion (a + BitVec.ofNat 64 i) j x := by
      unfold InRegion at hx ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    simp only [roomHeap_phys, if_neg hy]
  · left; simp only [roomHeap_phys, if_neg hx]

theorem roomHeap_union {a : BitVec 64} {i j : Nat} (hij : i + j ≤ 2 ^ 64)
    (f g : BitVec 64 → HeapCell) :
    (roomHeap a i f).union (roomHeap (a + BitVec.ofNat 64 i) j g) =
      roomHeap a (i + j) (fun x => if InRegion a i x then f x else g x) := by
  apply Heap.ext
  · funext x
    simp only [Heap.union_phys, roomHeap_phys]
    by_cases hx : InRegion a i x
    · have h2 : InRegion a (i + j) x := by unfold InRegion at hx ⊢; lia
      rw [if_pos hx, if_pos h2, if_pos hx]; rfl
    · rw [if_neg hx, Option.none_or]
      by_cases hy : InRegion (a + BitVec.ofNat 64 i) j x
      · have h2 : InRegion a (i + j) x := by unfold InRegion at hx hy ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [if_pos hy, if_pos h2, if_neg hx]
      · have h2 : ¬ InRegion a (i + j) x := by unfold InRegion at hx hy ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [if_neg hy, if_neg h2]
  · funext x; rfl

/-- **A room is its first `i` bytes beside the next `j`** (no wrap: `i + j ≤ 2 ^ 64`). Both directions, as an
equality of assertions: the mirror of `memRegion_split`. -/
theorem roomBytes_split (a : BitVec 64) (i j : Nat) (hij : i + j ≤ 2 ^ 64) :
    RoomBytes a (i + j) = RoomBytes a i ∗ RoomBytes (a + BitVec.ofNat 64 i) j := by
  ext h
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨roomHeap a i f, roomHeap (a + BitVec.ofNat 64 i) j f, roomHeap_disjoint hij f f, ?_,
      ⟨f, rfl⟩, ⟨f, rfl⟩⟩
    rw [roomHeap_union hij]
    congr 1; funext x; split <;> rfl
  · rintro ⟨h₁, h₂, _, rfl, ⟨f, rfl⟩, ⟨g, rfl⟩⟩
    exact ⟨fun x => if InRegion a i x then f x else g x, roomHeap_union hij f g⟩

/-- A room of no bytes is the empty heap. -/
theorem roomBytes_zero (a : BitVec 64) : RoomBytes a 0 = emp := by
  ext h
  constructor
  · rintro ⟨g, rfl⟩
    apply Heap.ext
    · funext x
      rw [roomHeap_phys, if_neg (show ¬ InRegion a 0 x by unfold InRegion; lia)]; rfl
    · funext x; rfl
  · intro hh
    refine ⟨fun _ => .rw 0, ?_⟩
    rw [SepProp.holds_emp_iff.mp hh]
    apply Heap.ext
    · funext x
      rw [roomHeap_phys, if_neg (show ¬ InRegion a 0 x by unfold InRegion; lia)]; rfl
    · funext x; rfl

/-- The all-owned heap of a room's bytes: the witness `sat_regain` is applied to. -/
def roomRwHeap (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) : Heap :=
  regionHeap base len (fun a => (g a).byte)

theorem roomRwHeap_plain (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) :
    Plain (roomRwHeap base len g) :=
  Plain.of_mapped rfl

@[simp] theorem roomRwHeap_phys (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) (a : BitVec 64) :
    (roomRwHeap base len g).phys a =
      if InRegion base len a then some (.rw (g a).byte) else none := rfl

/-- The read-only image of a room's all-owned heap: a read-only cell at every byte of the room. -/
theorem roImage_roomRw_phys (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) (a : BitVec 64) :
    (roImage (roomRwHeap base len g)).phys a =
      if InRegion base len a then some (.ro (g a).byte) else none := by
  by_cases hin : InRegion base len a
  · rw [if_pos hin]
    exact roImage_of_rw (by rw [roomRwHeap_phys, if_pos hin])
  · rw [if_neg hin]
    exact roImage_of_none (by rw [roomRwHeap_phys, if_neg hin])

/-- **The room's cells seen as a read-only image**: an owned cell and a read-only cell with the same byte are
the same to `KMatches`, and a read-only cell is disjoint from strictly more, so a room whose cells are mixed
satisfies the read-only image of the all-owned heap with the same bytes. -/
theorem sat_roomHeap_roImage {base : BitVec 64} {len : Nat} {g : BitVec 64 → HeapCell} {G : SepProp}
    {m : Mem 64} (h : m ⊨ exactly (roomHeap base len g) ∗ G) :
    m ⊨ exactly (roImage (roomRwHeap base len g)) ∗ G := by
  obtain ⟨hG, hd, hGh, hM⟩ := sat_exactly_sepConj_iff.mp h
  refine sat_exactly_sepConj_iff.mpr ⟨hG, ⟨fun a => ?_, fun a => Or.inl rfl⟩, hGh, fun a c hc => ?_⟩
  ·
    have hda := hd.1 a
    rw [roImage_roomRw_phys]
    by_cases hin : InRegion base len a
    · rw [if_pos hin]
      rw [roomHeap_phys, if_pos hin] at hda
      rcases hda with h0 | h0 | ⟨b, hb1, hb2⟩
      · exact absurd h0 (by simp)
      · exact Or.inr (Or.inl h0)
      · refine Or.inr (Or.inr ⟨b, ?_, hb2⟩)
        rw [show g a = HeapCell.ro b from Option.some_inj.mp hb1]
        rfl
    · rw [if_neg hin]; exact Or.inl rfl
  ·
    by_cases hin : InRegion base len a
    · have himg : (roImage (roomRwHeap base len g)).phys a = some (.ro (g a).byte) := by
        rw [roImage_roomRw_phys, if_pos hin]
      rw [union_phys_left himg] at hc
      have hroom : (roomHeap base len g).phys a = some (g a) := by
        rw [roomHeap_phys, if_pos hin]
      have := hM a (g a) (union_phys_left hroom)
      rw [show c = HeapCell.ro (g a).byte from (Option.some_inj.mp hc).symm]
      exact this
    · have himg : (roImage (roomRwHeap base len g)).phys a = none := by
        rw [roImage_roomRw_phys, if_neg hin]
      have hroom : (roomHeap base len g).phys a = none := by
        rw [roomHeap_phys, if_neg hin]
      rw [union_phys_right himg] at hc
      exact hM a c (by rw [union_phys_right hroom]; exact hc)

/-- The all-owned heap of a room IS an owned region. -/
theorem exactly_roomRw_memRegion (base : BitVec 64) (len : Nat) (g : BitVec 64 → HeapCell) :
    exactly (roomRwHeap base len g) ⊢ memRegion base len :=
  fun _ hh => ⟨fun a => (g a).byte, hh⟩

/-- **THE REGAIN**: a room the callee left with read-only cells in it comes back OWNED, provided the frame at
the return holds no cell where the room is owned (`AvoidRW`, met either by `AvoidRW.of_noRO` or by plain
disjointness from the region). -/
theorem sat_roomBytes_regain {base : BitVec 64} {len : Nat} {G : SepProp} {m : Mem 64}
    (hav : ∀ g : BitVec 64 → HeapCell, AvoidRW (roomRwHeap base len g) G)
    (h : m ⊨ RoomBytes base len ∗ G) : m ⊨ memRegion base len ∗ G := by
  obtain ⟨_, ⟨h1, h2, hdd, rfl, hg, hGh⟩, hM⟩ := h
  obtain ⟨g, rfl⟩ := hg
  have h1' : m ⊨ exactly (roomHeap base len g) ∗ G := ⟨_, ⟨_, h2, hdd, rfl, rfl, hGh⟩, hM⟩
  have h3 := sat_regain (roomRwHeap_plain base len g) (hav g) (sat_roomHeap_roImage (G := G) h1')
  obtain ⟨_, ⟨ha, hb, hdb, rfl, hae, hbh⟩, hM2⟩ := h3
  exact ⟨_, ⟨ha, hb, hdb, rfl, exactly_roomRw_memRegion base len g ha hae, hbh⟩, hM2⟩

end X86WP.Heap
