import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Pick
import X86WP.Heap.Region

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.ListBuf

/-- The list buffer at `A` after `hs.length` of the words `ws` were rewritten into the 32-bit cells `hs`. -/
def LB (A : BitVec 64) (ws : List (BitVec 64)) (hs : List (BitVec 32)) : SepProp :=
  (A ↦₃₂* hs) ∗ (memRegion (A + BitVec.ofNat 64 (4 * hs.length)) (4 * hs.length) ∗
    ((A + BitVec.ofNat 64 (8 * hs.length)) ↦₆₄* ws.drop hs.length))

theorem addr_add' (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- Nothing rewritten: the words. -/
theorem LB_nil (A : BitVec 64) (ws : List (BitVec 64)) : LB A ws [] = (A ↦₆₄* ws) := by
  simp only [LB, pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero, emp_sepConj,
    List.drop_zero]
  rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]

/-- The load of word `i` (an assumption for the stepper, at the address as the rule computes it). -/
theorem LB_rd {P F : SepProp} {A : BitVec 64} {ws : List (BitVec 64)} {hs : List (BitVec 32)}
    (h : P ⊢ LB A ws hs ∗ F) (hi : hs.length < ws.length) {addr : BitVec 64}
    (haddr : addr = A + BitVec.ofNat 64 (8 * hs.length)) :
    MemRd (Satisfies P) addr .W64 (ws.getD hs.length 0#64) := by
  subst haddr
  unfold LB at h
  rw [List.drop_eq_getElem_cons hi, pointsToWords64_cons, sepConj_left_comm (memRegion _ _),
    sepConj_left_comm (A ↦₃₂* hs), sepConj_assoc] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact MemRd.of_pts64 h

/-- The buffer before the write of handle `i`: the 4 bytes at `A + 4i` owned, the rest for the next step. -/
theorem LB_open {A : BitVec 64} {ws : List (BitVec 64)} {hs : List (BitVec 32)}
    (hi : hs.length < ws.length) (hb : 8 * ws.length < 2 ^ 64) :
    LB A ws hs ⊢ memRegion (A + BitVec.ofNat 64 (4 * hs.length)) 4 ∗
      ((A ↦₃₂* hs) ∗ (memRegion (A + BitVec.ofNat 64 (4 * (hs.length + 1))) (4 * (hs.length + 1)) ∗
        ((A + BitVec.ofNat 64 (8 * (hs.length + 1))) ↦₆₄* ws.drop (hs.length + 1)))) := by
  unfold LB
  rw [List.drop_eq_getElem_cons hi, pointsToWords64_cons]
  have e1 : A + BitVec.ofNat 64 (8 * hs.length) + 8#64 = A + BitVec.ofNat 64 (8 * (hs.length + 1)) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add']; congr 2
  rw [e1]
  have hsplit : memRegion (A + BitVec.ofNat 64 (4 * hs.length)) (4 * hs.length) ∗
      memRegion (A + BitVec.ofNat 64 (8 * hs.length)) 8 =
      memRegion (A + BitVec.ofNat 64 (4 * hs.length)) 4 ∗
        memRegion (A + BitVec.ofNat 64 (4 * (hs.length + 1))) (4 * (hs.length + 1)) := by
    have e2 : A + BitVec.ofNat 64 (4 * hs.length) + BitVec.ofNat 64 (4 * hs.length) =
        A + BitVec.ofNat 64 (8 * hs.length) := by rw [addr_add']; congr 2; omega
    have e3 : A + BitVec.ofNat 64 (4 * hs.length) + BitVec.ofNat 64 4 =
        A + BitVec.ofNat 64 (4 * (hs.length + 1)) := by rw [addr_add']; congr 2
    rw [← e2, ← memRegion_split _ _ _ (by omega), show 4 * hs.length + 8 = 4 + 4 * (hs.length + 1) by omega,
      memRegion_split _ _ _ (by omega), e3]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (pointsTo64_memRegion _ _)))) ?_
  rw [← sepConj_assoc (memRegion _ _) (memRegion _ _), hsplit, sepConj_assoc, sepConj_left_comm]
  exact entails_refl _

/-- One more handle at the end of the rewritten cells. -/
theorem LB_close {A : BitVec 64} {ws : List (BitVec 64)} {hs : List (BitVec 32)} (v : BitVec 32) :
    ((A + BitVec.ofNat 64 (4 * hs.length)) ↦₃₂ v) ∗
      ((A ↦₃₂* hs) ∗ (memRegion (A + BitVec.ofNat 64 (4 * (hs.length + 1))) (4 * (hs.length + 1)) ∗
        ((A + BitVec.ofNat 64 (8 * (hs.length + 1))) ↦₆₄* ws.drop (hs.length + 1)))) ⊢
      LB A ws (hs ++ [v]) := by
  unfold LB
  rw [pointsToWords32_append, pointsToWords32_cons, pointsToWords32_nil, sepConj_emp, List.length_append,
    List.length_singleton, sepConj_assoc, ← sepConj_left_comm]
  exact entails_refl _

/-- The store of handle `i` (an assumption for the stepper, at the address as the rule computes it). -/
theorem LB_wr {P F : SepProp} {A : BitVec 64} {ws : List (BitVec 64)} {hs : List (BitVec 32)}
    (h : P ⊢ LB A ws hs ∗ F) (hi : hs.length < ws.length) (hb : 8 * ws.length < 2 ^ 64) {addr : BitVec 64}
    (haddr : addr = A + BitVec.ofNat 64 (4 * hs.length)) (v : BitVec 32) :
    MemWr (Satisfies P) addr .W32 v (Satisfies (LB A ws (hs ++ [v]) ∗ F)) := by
  subst haddr
  have h' := entails_trans h (sepConj_mono_left (LB_open (A := A) hi hb))
  rw [sepConj_assoc] at h'
  refine MemWr.weaken (MemWr.of_region32 h') ?_
  intro m hm
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (LB_close v)) hm

/-- All words rewritten: the handles and the owned upper half. -/
theorem LB_full {A : BitVec 64} {ws : List (BitVec 64)} {hs : List (BitVec 32)} (hl : hs.length = ws.length) :
    LB A ws hs = ((A ↦₃₂* hs) ∗ memRegion (A + BitVec.ofNat 64 (4 * ws.length)) (4 * ws.length)) := by
  unfold LB
  rw [hl, List.drop_length, pointsToWords64_nil, sepConj_emp]

theorem words32_region (A : BitVec 64) (hs : List (BitVec 32)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    (A ↦₃₂* hs) ⊢ memRegion A (4 * hs.length) := by
  induction hs generalizing A with
  | nil => rw [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    refine sepConj_mono ?_ (ih _ (by simp only [List.length_cons] at hb; omega))
    have := pointsToBytes_memRegion A [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← pointsTo32_eq] at this
    exact this

/-- The rewritten buffer as owned bytes again. -/
theorem LB_region {A : BitVec 64} {ws : List (BitVec 64)} {hs : List (BitVec 32)} (hl : hs.length = ws.length)
    (hb : 8 * ws.length < 2 ^ 64) : LB A ws hs ⊢ memRegion A (8 * ws.length) := by
  rw [LB_full hl, show 8 * ws.length = 4 * ws.length + 4 * ws.length by omega,
    memRegion_split _ _ _ (by omega)]
  exact sepConj_mono_left (hl ▸ words32_region A hs (by omega))

end ConLecheX86.Prove.F1.ListBuf
