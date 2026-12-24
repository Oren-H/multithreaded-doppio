import ConLecheX86.Prove.F11.DpinsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11

variable [XHost] (T : TierI)

namespace R7

/-- The memory at the return of `ib_target_pins`: the frame given back as stack bytes, the room's top word back
at the entry top `rt`, the lists and the free bytes the room's free bytes again, the views closed. -/
theorem ret_ent {S rb rt rl top r lo : BitVec 64} {KC KW WC PC LS R : SepProp}
    (t : MachineData) (ra : Int64) (L2 : BitVec 64) (v32 : BitVec 32)
    (hWC : WC ⊢ PC) (hL : LS ⊢ memRegion rt (top.toNat - rt.toNat))
    (h1 : rt.toNat ≤ top.toNat) (h2 : top.toNat ≤ rl.toNat)
    (hlo : lo.toNat + 72 ≤ (r + 72#64).toNat) :
    ((S + 944#64) ↦₆₄ rt) ∗ (FrameM t ra rt (some L2) (some v32) none r ∗ KC ∗ KW ∗
      (((S + 936#64) ↦₆₄ rb) ∗ ((S + 952#64) ↦₆₄ rl) ∗ memRegion top (rl.toNat - top.toNat)) ∗ WC ∗
      LS ∗ memRegion lo (r.toNat - lo.toNat) ∗ R) ⊢
    memRegion (r + 72#64) 8 ∗ ((KC ∗ KW ∗ IbRoom S rb rt rl ∗ PC ∗ memRegion rt (rt.toNat - rt.toNat) ∗
      memRegion lo ((r + 72#64).toNat - lo.toNat)) ∗ R) := by
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono hWC (sepConj_mono_left hL))))))) ?_
  rw [frame72 hlo]
  have a1 : r + 72#64 - 8#64 = r + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r + 72#64 - 16#64 = r + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r + 72#64 - 24#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r + 72#64 - 32#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : r + 72#64 - 36#64 = r + 36#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : r + 72#64 - 40#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a7 : r + 72#64 - 48#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a8 : r + 72#64 - 56#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a9 : r + 72#64 - 72#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, Nat.sub_self, memRegion_zero]
  simp only [FrameM, Slot32, Slot24, SlotB, IbRoom]
  rw [← room_back h1 h2]
  xent

theorem membersWords_ge : ∀ l : List CInfoH, 4 * l.length ≤ ConLecheX86.Prove.F1.Decl.membersWords l
  | [] => by simp [ConLecheX86.Prove.F1.Decl.membersWords]
  | m :: ms => by
    have := membersWords_ge ms
    have hm : 4 ≤ ConLecheX86.Prove.F1.Decl.ciWords m := by
      cases m <;> simp [ConLecheX86.Prove.F1.Decl.ciWords]
    simp only [ConLecheX86.Prove.F1.Decl.membersWords, List.length_cons]
    lia

theorem w32_eq (a : BitVec 64) (vs : List (BitVec 32)) : W32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    show ((a ↦₃₂ v) ∗ W32 (a + 4#64) vs) = ((a ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (a + 4#64) vs)
    rw [ih]

theorem holds_set {lv : List (BitVec 32)} {l : List Handle} {q : Nat} {v : BitVec 32} (hq : q < lv.length)
    (h : ListHolds lv l q) (hv : v.toNat = l.getD q 0) : ListHolds (lv.set q v) l (q + 1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD]
    exact h j hj
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hq]
    exact hv

end R7

end ConLecheX86.Prove.F11.Pins
