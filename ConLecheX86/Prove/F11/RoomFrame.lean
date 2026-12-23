import ConLecheX86.Prove.F11.RoomLend

open Kraken.X64

namespace X86WP.Heap

open SepProp Lend

/-- **The frame with no cell inside `[base, base + len)`.** The room's analogue of `Lend.restrictRW`, which
narrows a frame off a HEAP's read-write cells; here the addresses are given by a region, so the assertion does
not mention the room's contents and survives the callee's writes. -/
def restrictReg (base : BitVec 64) (len : Nat) (F : SepProp) : SepProp :=
  ⟨fun h => F.holds h ∧ ∀ a, InRegion base len a → h.phys a = none⟩

theorem restrictReg_le (base : BitVec 64) (len : Nat) (F : SepProp) : restrictReg base len F ⊢ F :=
  fun _ hh => hh.1

theorem restrictReg_sepConj (base : BitVec 64) (len : Nat) (A B : SepProp) :
    restrictReg base len (A ∗ B) ⊢ restrictReg base len A ∗ restrictReg base len B := by
  rintro h ⟨⟨hA, hB, hd, rfl, hAh, hBh⟩, hn⟩
  refine ⟨hA, hB, hd, rfl, ⟨hAh, fun a hin => ?_⟩, ⟨hBh, fun a hin => ?_⟩⟩
  · have hu := hn a hin
    simp only [Heap.union_phys] at hu
    cases ha : hA.phys a with
    | none => rfl
    | some c => rw [ha, Option.some_or] at hu; exact absurd hu (by simp)
  · have hu := hn a hin
    simp only [Heap.union_phys] at hu
    cases ha : hA.phys a with
    | none => rw [ha, Option.none_or] at hu; exact hu
    | some c => rw [ha, Option.some_or] at hu; exact absurd hu (by simp)

theorem restrictReg_intro {base : BitVec 64} {len : Nat} (Q F : SepProp)
    (hQ : Q ⊢ memRegion base len ∗ anyHeap) : Q ∗ F ⊢ Q ∗ restrictReg base len F := by
  rintro h ⟨h₁, h₂, hd, rfl, hQh, hFh⟩
  refine ⟨h₁, h₂, hd, rfl, hQh, hFh, fun a hin => ?_⟩
  obtain ⟨hr, hrest, hdr, rfl, ⟨f, rfl⟩, -⟩ := hQ h₁ hQh
  refine disj_none_of_rw (b := f a) hd (union_phys_left ?_)
  show (if InRegion base len a then some (HeapCell.rw (f a)) else none) = some (HeapCell.rw (f a))
  rw [if_pos hin]

theorem inRegion_sub {b₁ b₂ : BitVec 64} {n₁ n₂ : Nat} (hnw : b₁.toNat + n₁ ≤ 2 ^ 64)
    (hlo : b₁.toNat ≤ b₂.toNat) (hhi : b₂.toNat + n₂ ≤ b₁.toNat + n₁) (a : BitVec 64)
    (h : InRegion b₂ n₂ a) : InRegion b₁ n₁ a := by
  have h1 := a.isLt
  have h2 := b₁.isLt
  have h3 := b₂.isLt
  simp only [InRegion, BitVec.toNat_sub] at h ⊢
  omega

theorem restrictReg_sub {b₁ b₂ : BitVec 64} {n₁ n₂ : Nat} (F : SepProp)
    (hnw : b₁.toNat + n₁ ≤ 2 ^ 64) (hlo : b₁.toNat ≤ b₂.toNat) (hhi : b₂.toNat + n₂ ≤ b₁.toNat + n₁) :
    restrictReg b₁ n₁ F ⊢ restrictReg b₂ n₂ F :=
  fun _ hh => ⟨hh.1, fun a hin => hh.2 a (inRegion_sub hnw hlo hhi a hin)⟩

/-- `AvoidRW` is antitone in its assertion: a stronger assertion avoids whatever a weaker one avoids. Needed by
a caller that narrows TWO spans of the room, since the second narrowing wraps the first
(`restrictReg b₁ n₁ (restrictReg b₂ n₂ F)`) and the inner one is reached through `restrictReg_le`. -/
theorem AvoidRW.mono {h₁ : Heap} {A B : SepProp} (hab : A ⊢ B) (hB : AvoidRW h₁ B) : AvoidRW h₁ A :=
  fun hg hgh hd a b ha => hB hg (hab hg hgh) hd a b ha

/-- **Reading it back at the return**: a frame narrowed off the room avoids the room's read-write cells, for
EVERY contents the callee may have left there. -/
theorem avoidRW_restrictReg (base : BitVec 64) (len : Nat) (F : SepProp)
    (g : BitVec 64 → HeapCell) : AvoidRW (roomRwHeap base len g) (restrictReg base len F) := by
  intro hg hgh _ a b ha
  by_cases hin : InRegion base len a
  · exact hgh.2 a hin
  · rw [roomRwHeap_phys, if_neg hin] at ha
    exact absurd ha (by simp)

end X86WP.Heap

namespace ConLecheX86.Prove.F11

open X86WP.Heap SepProp ConLecheX86.Prove.F7
open X86WP (XHost)

end ConLecheX86.Prove.F11
