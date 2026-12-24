import ConLecheX86.F2.Store.Tables2
import X86WP.Heap.Bridge

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Kept.WkTab

def doorReg (S : BitVec 64) : SepProp := memRegion (S + 3920#64) 12 ∗ memRegion (S + 3992#64) 8 ∗ memRegion (S + 4008#64) 12 ∗ memRegion (S + 4024#64) 8

def doorCellsE (S : BitVec 64) (e : BitVec 32) : SepProp := doorReg S ∗ ((S + 4020#64) ↦₃₂ e)

def doorCells (S : BitVec 64) : SepProp := doorReg S ∗ memRegion (S + 4020#64) 4

theorem word_bytes (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem bytes_word (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  have hl : bs.length = 4 := hb.1
  have hv : bytesW .W32 (BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec))) = bs := by
    have hb' := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
    simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
    rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb']
    simp [List.map_map, Function.comp_def]
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  show (a ↦₃₂ _).holds h
  rw [show (a ↦₃₂ BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec))) = (a ↦ₛ bytesW .W32 _) from ptsW_eq .W32 a _, hv]
  exact hb.2

theorem bytes_word64 (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  rw [memRegion_cells a 1 (by decide)]
  refine sepExists_elim fun v => ?_
  refine entails_trans (Entails.of_eq (sepConj_emp _)) (sepExists_intro (P := fun v : BitVec 64 => a ↦₆₄ v) v)

structure DoorW where
  sp : BitVec 64
  d : BitVec 32
  bx : BitVec 64
  c12 : BitVec 64
  nd : BitVec 32
  bp : BitVec 64

def doorWords (S : BitVec 64) (w : DoorW) : SepProp :=
  ((S + 3920#64) ↦₆₄ w.sp) ∗ ((S + 3928#64) ↦₃₂ w.d) ∗ ((S + 3992#64) ↦₆₄ w.bx) ∗ ((S + 4008#64) ↦₆₄ w.c12) ∗ ((S + 4016#64) ↦₃₂ w.nd) ∗ ((S + 4024#64) ↦₆₄ w.bp)

theorem reg12 (S : BitVec 64) (o : BitVec 64) : memRegion (S + o) 12 = memRegion (S + o) 8 ∗ memRegion (S + (o + 8#64)) 4 := by
  rw [show (12 : Nat) = 8 + 4 from rfl, memRegion_split _ 8 4 (by decide), BitVec.add_assoc]

theorem ac_six (a b c d e f : SepProp) : (a ∗ b) ∗ (c ∗ ((d ∗ e) ∗ f)) = a ∗ (b ∗ (c ∗ (d ∗ (e ∗ f)))) := by rw [sepConj_assoc, sepConj_assoc d e f]

theorem doorReg_eq (S : BitVec 64) :
    doorReg S = memRegion (S + 3920#64) 8 ∗ (memRegion (S + 3928#64) 4 ∗ (memRegion (S + 3992#64) 8 ∗ (memRegion (S + 4008#64) 8 ∗ (memRegion (S + 4016#64) 4 ∗ memRegion (S + 4024#64) 8)))) := by
  unfold doorReg
  rw [reg12 S 3920#64, reg12 S 4008#64, show (3920#64 : BitVec 64) + 8#64 = 3928#64 from rfl, show (4008#64 : BitVec 64) + 8#64 = 4016#64 from rfl]
  exact ac_six _ _ _ _ _ _

theorem door_in (S : BitVec 64) (w : DoorW) : doorWords S w ⊢ doorReg S := by
  rw [doorReg_eq]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (word_bytes _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (word_bytes _ _) (pointsTo64_memRegion _ _)))))

theorem door_out (S : BitVec 64) : doorReg S ⊢ ∃∗ w : DoorW, doorWords S w := by
  rw [doorReg_eq]
  rintro h ⟨h1, r1, d1, rfl, a1, h2, r2, d2, rfl, a2, h3, r3, d3, rfl, a3, h4, r4, d4, rfl, a4, h5, r5, d5, rfl, a5, a6⟩
  obtain ⟨v1, a1⟩ := bytes_word64 _ _ a1
  obtain ⟨v2, a2⟩ := bytes_word _ _ a2
  obtain ⟨v3, a3⟩ := bytes_word64 _ _ a3
  obtain ⟨v4, a4⟩ := bytes_word64 _ _ a4
  obtain ⟨v5, a5⟩ := bytes_word _ _ a5
  obtain ⟨v6, a6⟩ := bytes_word64 _ _ a6
  exact ⟨⟨v1, v2, v3, v4, v5, v6⟩, h1, _, d1, rfl, a1, h2, _, d2, rfl, a2, h3, _, d3, rfl, a3, h4, _, d4, rfl, a4, h5, _, d5, rfl, a5, a6⟩

theorem door_open (S : BitVec 64) : doorCells S ⊢ ∃∗ e : BitVec 32, doorCellsE S e := by
  rintro h ⟨h1, h2, hd, rfl, ha, hb⟩
  obtain ⟨e, hb⟩ := bytes_word _ _ hb
  exact ⟨e, h1, h2, hd, rfl, ha, hb⟩

theorem door_shut (S : BitVec 64) (e : BitVec 32) : doorCellsE S e ⊢ doorCells S := sepConj_mono_right (word_bytes _ _)

def doorLeft (S : BitVec 64) : SepProp :=
  (memRegion (S + 3928#64) 4 ∗ (memRegion (S + 3992#64) 8 ∗ (memRegion (S + 4008#64) 8 ∗ (memRegion (S + 4016#64) 4 ∗ memRegion (S + 4024#64) 8)))) ∗ memRegion (S + 4020#64) 4

theorem doorCells_slot (S : BitVec 64) : doorCells S = memRegion (S + 3920#64) 8 ∗ doorLeft S := by
  unfold doorCells doorLeft
  rw [doorReg_eq]
  exact sepConj_assoc _ _ _

theorem door_acc [XHost] {S : BitVec 64} (h : WrOK S 4096) :
    WrOK (S + 3920#64) 8 ∧ WrOK (S + 3928#64) 4 ∧ WrOK (S + 3992#64) 8 ∧ WrOK (S + 4008#64) 8 ∧ WrOK (S + 4016#64) 4 ∧ WrOK (S + 4020#64) 4 ∧ WrOK (S + 4024#64) 8 :=
  ⟨h.sub 3920 8 (by decide), h.sub 3928 4 (by decide), h.sub 3992 8 (by decide), h.sub 4008 8 (by decide), h.sub 4016 4 (by decide), h.sub 4020 4 (by decide), h.sub 4024 8 (by decide)⟩

theorem doorReg_noro (S : BitVec 64) : (doorReg S).NoRO := NoRO.sepConj (NoRO.memRegion _ _) (NoRO.sepConj (NoRO.memRegion _ _) (NoRO.sepConj (NoRO.memRegion _ _) (NoRO.memRegion _ _)))

theorem doorCells_noro (S : BitVec 64) : (doorCells S).NoRO := NoRO.sepConj (doorReg_noro S) (NoRO.memRegion _ _)

theorem doorCellsE_noro (S : BitVec 64) (e : BitVec 32) : (doorCellsE S e).NoRO := NoRO.sepConj (doorReg_noro S) (NoRO.pointsTo32 _ _)

def doorT (V : Tables2) (e : BitVec 32) : Tables2 where
  Img := V.Img
  cells S vi := doorCellsE S e ∗ V.cells S vi
  ok := V.ok
  acc := V.acc
  noro S vi := NoRO.sepConj (doorCellsE_noro S e) (V.noro S vi)

end ConLecheX86.Hand.Kept.WkTab
