import ConLecheX86.Prove.F11.RoomFrame
import ConLecheX86.Prove.F11.RoomTile

open Kraken.X64

namespace X86WP.Heap

open SepProp Lend

/-! ## One piece -/

/-- A written 64-bit word is eight owned bytes. -/
theorem region_of_word64 (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 :=
  pointsTo64_memRegion a v

/-- **A written word record is the span its words cover.** The arm's shape chunks, table record and install
records are all of this kind. -/
theorem region_of_words64 : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact Entails.refl _
  | w :: ws, a, hle => by
    rw [List.length_cons] at hle
    rw [pointsToWords64_cons, List.length_cons,
      show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (region_of_word64 a w) (region_of_words64 ws (a + 8#64) (by omega))

/-- The same between two addresses, which is how a chain meets it. -/
theorem region_of_words64_span (a b : BitVec 64) (ws : List (BitVec 64))
    (hb : b.toNat - a.toNat = 8 * ws.length) (hw : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (b.toNat - a.toNat) := by
  rw [hb]; exact region_of_words64 ws a hw

/-- One stretch of OWNED bytes per step of the chain. -/
def OwnChain : BitVec 64 → List (BitVec 64) → BitVec 64 → SepProp
  | a, [], rt => memRegion a (rt.toNat - a.toNat)
  | a, b :: bs, rt => memRegion a (b.toNat - a.toNat) ∗ OwnChain b bs rt

@[simp] theorem ownChain_nil (a rt : BitVec 64) :
    OwnChain a [] rt = memRegion a (rt.toNat - a.toNat) := rfl

@[simp] theorem ownChain_cons (a b rt : BitVec 64) (bs : List (BitVec 64)) :
    OwnChain a (b :: bs) rt = memRegion a (b.toNat - a.toNat) ∗ OwnChain b bs rt := rfl

/-- **THE LEMMA THE ARM'S RETURN NEEDS.** Six pieces in address order beside the rest of the heap become the
room's used part, owned. -/
theorem arm_regain {rb rt1 rt2 r1 r2 rt3' rt3 : BitVec 64} {P1 P2 P3 P4 P5 P6 G : SepProp} {m : Mem 64}
    (h1 : rb.toNat ≤ rt1.toNat) (h2 : rt1.toNat ≤ rt2.toNat) (h3 : rt2.toNat ≤ r1.toNat)
    (h4 : r1.toNat ≤ r2.toNat) (h5 : r2.toNat ≤ rt3'.toNat) (h6 : rt3'.toNat ≤ rt3.toNat)
    (hP1 : P1 ⊢ RoomBytes rb (rt1.toNat - rb.toNat))
    (hP2 : P2 ⊢ RoomBytes rt1 (rt2.toNat - rt1.toNat))
    (hP3 : P3 ⊢ RoomBytes rt2 (r1.toNat - rt2.toNat))
    (hP4 : P4 ⊢ RoomBytes r1 (r2.toNat - r1.toNat))
    (hP5 : P5 ⊢ RoomBytes r2 (rt3'.toNat - r2.toNat))
    (hP6 : P6 ⊢ RoomBytes rt3' (rt3.toNat - rt3'.toNat))
    (hav : ∀ g : BitVec 64 → HeapCell, AvoidRW (roomRwHeap rb (rt3.toNat - rb.toNat) g) G)
    (h : m ⊨ (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6) ∗ G) :
    m ⊨ memRegion rb (rt3.toNat - rb.toNat) ∗ G := by
  have htile : P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ⊢ RoomBytes rb (rt3.toNat - rb.toNat) :=
    entails_trans
      (sepConj_mono hP1 (sepConj_mono hP2 (sepConj_mono hP3 (sepConj_mono hP4
        (sepConj_mono hP5 hP6)))))
      (roomChain_span (bs := [rt1, rt2, r1, r2, rt3']) ⟨h1, h2, h3, h4, h5, h6⟩)
  exact sat_roomBytes_regain hav (Satisfies.mono (sepConj_mono_left htile) h)

/-- **The same with the side condition discharged**, for the shape an arm actually has: everything beside the
room and the frame is `NoRO`, and the frame carries the entry narrowing. `rl` is the room's limit, so the
narrowing covers the whole room and in particular the used part. -/
theorem arm_regain_restrict {rb rt1 rt2 r1 r2 rt3' rt3 rl : BitVec 64}
    {P1 P2 P3 P4 P5 P6 G0 F : SepProp} {m : Mem 64}
    (h1 : rb.toNat ≤ rt1.toNat) (h2 : rt1.toNat ≤ rt2.toNat) (h3 : rt2.toNat ≤ r1.toNat)
    (h4 : r1.toNat ≤ r2.toNat) (h5 : r2.toNat ≤ rt3'.toNat) (h6 : rt3'.toNat ≤ rt3.toNat)
    (hrl : rt3.toNat ≤ rl.toNat) (hnw : rb.toNat + (rl.toNat - rb.toNat) ≤ 2 ^ 64)
    (hP1 : P1 ⊢ RoomBytes rb (rt1.toNat - rb.toNat))
    (hP2 : P2 ⊢ RoomBytes rt1 (rt2.toNat - rt1.toNat))
    (hP3 : P3 ⊢ RoomBytes rt2 (r1.toNat - rt2.toNat))
    (hP4 : P4 ⊢ RoomBytes r1 (r2.toNat - r1.toNat))
    (hP5 : P5 ⊢ RoomBytes r2 (rt3'.toNat - r2.toNat))
    (hP6 : P6 ⊢ RoomBytes rt3' (rt3.toNat - rt3'.toNat))
    (hG0 : SepProp.NoRO G0)
    (h : m ⊨ (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6) ∗ (G0 ∗ restrictReg rb (rl.toNat - rb.toNat) F)) :
    m ⊨ memRegion rb (rt3.toNat - rb.toNat) ∗ (G0 ∗ restrictReg rb (rl.toNat - rb.toNat) F) :=
  arm_regain h1 h2 h3 h4 h5 h6 hP1 hP2 hP3 hP4 hP5 hP6
    (fun g => AvoidRW.sepConj (AvoidRW.of_noRO hG0)
      (AvoidRW.mono
        (restrictReg_sub F hnw (Nat.le_refl _) (by omega))
        (avoidRW_restrictReg rb (rt3.toNat - rb.toNat) F g)))
    h

end X86WP.Heap
