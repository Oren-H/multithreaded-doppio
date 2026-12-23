import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.Prove.F11.RoomRegainRO
import ConLecheX86.Prove.F11.RoomLend

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.PassRoom

open X86WP.Heap.Lend

/-- The room's bytes `[x, y)`, each owned or read-only. -/
abbrev RoomSpan (x y : BitVec 64) : SepProp := RoomBytes x (y.toNat - x.toNat)

/-- Two touching spans are one. -/
theorem roomSpan_join {x y z : BitVec 64} (hxy : x.toNat ≤ y.toNat) (hyz : y.toNat ≤ z.toNat) :
    RoomSpan x y ∗ RoomSpan y z = RoomSpan x z := by
  have hsum : z.toNat - x.toNat = (y.toNat - x.toNat) + (z.toNat - y.toNat) := by omega
  have hy : x + BitVec.ofNat 64 (y.toNat - x.toNat) = y := by
    apply BitVec.eq_of_toNat_eq
    have hyl := y.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := y.toNat - x.toNat) (by omega),
      show x.toNat + (y.toNat - x.toNat) = y.toNat by omega]
    exact Nat.mod_eq_of_lt hyl
  unfold RoomSpan
  have hzl := z.isLt
  rw [hsum, roomBytes_split x _ _ (by omega), hy]

/-- An empty span. -/
theorem roomSpan_self (x : BitVec 64) : RoomSpan x x = emp := by
  unfold RoomSpan; rw [Nat.sub_self]; exact roomBytes_zero x

/-- Every read-only cell of a span lies in the room around it (the lending rule's `hout`). -/
theorem roInside_roomBytes {base x : BitVec 64} {len n : Nat}
    (h1 : base.toNat ≤ x.toNat) (h2 : x.toNat + n ≤ base.toNat + len) :
    ROInside base len (RoomBytes x n) := by
  intro h hq a b hc
  obtain ⟨g, rfl⟩ := hq
  simp only [roomHeap_phys] at hc
  split at hc
  · rename_i hin
    unfold InRegion at hin ⊢
    rw [BitVec.toNat_sub] at hin ⊢
    have := a.isLt; have := x.isLt; have := base.isLt
    omega
  · exact absurd hc (by simp)

/-- The read-only image of a room heap is a room heap. -/
theorem roImage_roomHeap (x : BitVec 64) (n : Nat) (g : BitVec 64 → HeapCell) :
    roImage (roomHeap x n g) = roomHeap x n (fun a => match g a with | .rw b => .ro b | c => c) := by
  have hp : (roImage (roomHeap x n g)).phys =
      (roomHeap x n (fun a => match g a with | .rw b => .ro b | c => c)).phys := by
    funext a
    simp only [roImage_phys, roomHeap_phys]
    by_cases hin : InRegion x n a
    · simp only [hin, ite_true]; cases g a <;> rfl
    · simp only [hin, ite_false]
  cases hh : roImage (roomHeap x n g)
  rw [hh] at hp
  simp only at hp
  subst hp
  congr
  funext a
  have := congrArg (fun h => h.mapped a) hh
  simpa using this.symm

/-- A frozen piece keeps its bytes as a span too. -/
theorem freezes_room {P Pro : SepProp} {x : BitVec 64} {n : Nat}
    (hf : NestSt.Freezes P Pro) (hr : P ⊢ RoomBytes x n) : NestSt.Freezes P (Pro ∗ RoomBytes x n) := by
  intro h hP
  obtain ⟨hpl, hpro⟩ := hf h hP
  refine ⟨hpl, ?_⟩
  obtain ⟨g, hg⟩ := hr h hP
  have hrb : (RoomBytes x n).holds (roImage h) := by
    rw [show h = roomHeap x n g from hg, roImage_roomHeap]
    exact ⟨_, rfl⟩
  have hsub : SubPlain (roImage h) (roImage h) := ⟨fun _ _ hc => hc, by funext a; exact roImage_mapped h a⟩
  have hdup := exactly_dup (fun a c hc => roImage_cells_ro hpl hc) hsub (roImage h) rfl
  exact sepConj_mono (exactly_le hpro) (exactly_le hrb) _ hdup

/-- **A read-only piece inside a group, held once more beside it** (the group keeps its copy; the new copy goes
to a later conjunct). -/
theorem dup_into {D A B R : SepProp} (hD : ROPlain D) : (A ∗ D ∗ B) ∗ R ⊢ (A ∗ D ∗ B) ∗ (D ∗ R) := by
  refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (Lend.dup hD)))) ?_
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.Prove.F11.Drv.PassRoom
