import ConLecheX86.Hand.Kept.SlotTab
import ConLecheX86.F2.Prove.Walk.KeyDown

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Hand.Kept.SlotTab
open ConLecheX86.F2.Prove.Walk.Wn (KeyLe keyLe_zero)

namespace ConLecheX86.Hand.Kept.WkTab

def wkFront : Nat := 16384

def wkArea : Nat := 8388608

def wkWords : Nat := 2 * (wkFront + wkArea)

def wkNodes : Nat := 16842752

def oWk1 : BitVec 64 := 58265728#64

def oWk : BitVec 64 := 7248805888#64

def oNd : BitVec 64 := 7114061824#64

def WkPlace (j : Nat) : Prop := j < wkFront + wkArea

def wkOff (j : Nat) : BitVec 64 :=
  if j < wkFront then BitVec.ofNat 64 (2 * j) - 27581936#64 else BitVec.ofNat 64 (2 * (j - wkFront)) + 871235584#64

structure WkSt where
  tree : BitVec 32
  turn : BitVec 32
  ser : BitVec 32
  ents : BitVec 32
  tab : List (BitVec 64)
  nodes : List (BitVec 64)
  mark : BitVec 64
  acct : BitVec 64
  took : BitVec 64
  kept : BitVec 32

def WkSt.cnt (w : WkSt) (a : BitVec 64) : Prop := aMark a = w.turn ∧ aRes a ≠ 0#32

structure WkOK (N : Nat) (w : WkSt) : Prop where
  len : w.tab.length = wkWords
  nlen : w.nodes.length = wkNodes
  turns : ∀ p, IsSlot w.tab p → (aMark (aW w.tab p)).toNat ≤ w.turn.toNat
  fresh : ∀ p, IsSlot w.tab p → w.cnt (aW w.tab p) → KeyLe N (kW w.tab p)

theorem WkOK.mono {N M : Nat} {w : WkSt} (h : WkOK N w) (hN : N ≤ M) : WkOK M w :=
  ⟨h.len, h.nlen, h.turns, fun p hp hc => (h.fresh p hp hc).mono hN⟩

theorem WkPlace.slot {p : Nat} (h : WkPlace p) {N : Nat} {w : WkSt} (hw : WkOK N w) : IsSlot w.tab p := by unfold IsSlot; rw [hw.len]; unfold wkWords; have : p < _ := h; lia

theorem WkOK.setMark {N : Nat} {w : WkSt} (h : WkOK N w) (m : BitVec 64) : WkOK N { w with mark := m } := ⟨h.len, h.nlen, h.turns, h.fresh⟩

theorem WkOK.hint {N : Nat} {w : WkSt} (h : WkOK N w) (a b c : BitVec 32) {ns : List (BitVec 64)} (hn : ns.length = wkNodes) (mk ac tk : BitVec 64) (kp : BitVec 32) :
    WkOK N ⟨a, w.turn, b, c, w.tab, ns, mk, ac, tk, kp⟩ := ⟨h.len, hn, h.turns, h.fresh⟩

theorem WkOK.turned {N : Nat} {w : WkSt} (h : WkOK N w) (ht : w.turn.toNat + 1 < 2 ^ 32) (M : Nat) : WkOK M { w with turn := w.turn + 1#32 } := by
  have e : (w.turn + 1#32).toNat = w.turn.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  refine ⟨h.len, h.nlen, fun p hp => ?_, fun p hp hc => ?_⟩
  · show _ ≤ (w.turn + 1#32).toNat
    rw [e]; exact Nat.le_succ_of_le (h.turns p hp)
  · have h3 := h.turns p hp
    have h2 : aMark (aW w.tab p) = w.turn + 1#32 := hc.1
    rw [h2, e] at h3
    lia

def entry (mk : BitVec 64) : WkSt := ⟨0#32, 0#32, 0#32, 0#32, List.replicate wkWords 0#64, List.replicate wkNodes 0#64, mk, 0#64, 0#64, 0#32⟩

theorem WkOK.entry (N : Nat) (mk : BitVec 64) : WkOK N (entry mk) := by
  refine ⟨List.length_replicate, List.length_replicate, fun p _ => ?_, fun p _ _ => ?_⟩
  · show (aMark (aW (List.replicate wkWords 0#64) p)).toNat ≤ 0
    rw [aW_zeros]; decide
  · show KeyLe N (kW (List.replicate wkWords 0#64) p)
    rw [kW_zeros]; exact keyLe_zero N

/-! ## The cells -/

def wkHints (S : BitVec 64) (w : WkSt) : SepProp :=
  ((S + 3896#64) ↦₃₂ w.tree) ∗ ((S + 3900#64) ↦₃₂ w.turn) ∗ ((S + 96#64) ↦₆₄ w.mark) ∗ ((S + 3936#64) ↦₆₄ w.acct) ∗ ((S + 3944#64) ↦₆₄ w.took) ∗ ((S + 3912#64) ↦₃₂ w.kept) ∗ ((S + 3904#64) ↦₃₂ w.ser) ∗ ((S + 3908#64) ↦₃₂ w.ents) ∗ ((S + oNd) ↦₆₄* w.nodes)

def WkCells (S : BitVec 64) (w : WkSt) : SepProp :=
  wkHints S w ∗ ((S + oWk1) ↦₆₄* w.tab.take (2 * wkFront)) ∗ ((S + oWk) ↦₆₄* w.tab.drop (2 * wkFront))

theorem wkCells_noro (S : BitVec 64) (w : WkSt) : (WkCells S w).NoRO :=
  NoRO.sepConj (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo32 _ _)
    (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.pointsToWords64 _ _))))))))) (NoRO.sepConj (NoRO.pointsToWords64 _ _) (NoRO.pointsToWords64 _ _))

def WkAcc [XHost] (S : BitVec 64) : Prop := WrOK (S + oWk1) (8 * (2 * wkFront)) ∧ WrOK (S + oWk) (8 * (2 * wkArea)) ∧ WrOK (S + oNd) (8 * wkNodes)

def wkRest (S : BitVec 64) (w : WkSt) (j : Nat) : SepProp :=
  wkHints S w ∗
    if j < wkFront then hole (S + oWk1) (w.tab.take (2 * wkFront)) j ∗ ((S + oWk) ↦₆₄* w.tab.drop (2 * wkFront))
    else ((S + oWk1) ↦₆₄* w.tab.take (2 * wkFront)) ∗ hole (S + oWk) (w.tab.drop (2 * wkFront)) (j - wkFront)

theorem off_front (S : BitVec 64) {j : Nat} (h : j < wkFront) : S + wkOff j * 8#64 + 278921216#64 = S + oWk1 + BitVec.ofNat 64 (16 * j) := by
  unfold wkOff oWk1; rw [ite_eq_left h]
  unfold wkFront at h
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem off_back (S : BitVec 64) {j : Nat} (h : wkFront ≤ j) : S + wkOff j * 8#64 + 278921216#64 = S + oWk + BitVec.ofNat 64 (16 * (j - wkFront)) := by
  unfold wkOff oWk; rw [ite_eq_right (Nat.not_lt.mpr h)]
  generalize j - wkFront = k
  rw [show 16 * k = 2 * k * 8 by lia, BitVec.ofNat_mul (2 * k) 8]
  generalize BitVec.ofNat 64 (2 * k) = a
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem off_ans (S : BitVec 64) (j : Nat) : S + wkOff j * 8#64 + 278921224#64 = S + wkOff j * 8#64 + 278921216#64 + 8#64 := by
  rw [BitVec.add_assoc (S + wkOff j * 8#64)]; rfl

theorem wkCells_open (S : BitVec 64) {w : WkSt} {j : Nat} (h : IsSlot w.tab j) :
    WkCells S w = ((S + wkOff j * 8#64 + 278921216#64) ↦₆₄ kW w.tab j) ∗ ((S + wkOff j * 8#64 + 278921224#64) ↦₆₄ aW w.tab j) ∗ wkRest S w j := by
  by_cases hj : j < wkFront
  · have h1 : IsSlot (w.tab.take (2 * wkFront)) j := by unfold IsSlot at h ⊢; rw [List.length_take]; lia
    rw [WkCells, wkRest, ite_eq_left hj, tab_open h1 (off_front S hj) (off_ans S j), kW_take hj, aW_take hj]
    ac_rfl
  · have hj' := Nat.not_lt.mp hj
    have h1 : IsSlot (w.tab.drop (2 * wkFront)) (j - wkFront) := by unfold IsSlot at h ⊢; rw [List.length_drop]; lia
    rw [WkCells, wkRest, ite_eq_right hj, tab_open h1 (off_back S hj') (off_ans S j), kW_drop hj', aW_drop hj']
    ac_rfl

theorem wkCells_put (S : BitVec 64) {w : WkSt} {j : Nat} (h : IsSlot w.tab j) (key a : BitVec 64) :
    WkCells S { w with tab := putKA w.tab j key a } = ((S + wkOff j * 8#64 + 278921216#64) ↦₆₄ key) ∗ ((S + wkOff j * 8#64 + 278921224#64) ↦₆₄ a) ∗ wkRest S w j := by
  show wkHints S w ∗ ((S + oWk1) ↦₆₄* (putKA w.tab j key a).take (2 * wkFront)) ∗
    ((S + oWk) ↦₆₄* (putKA w.tab j key a).drop (2 * wkFront)) = _
  by_cases hj : j < wkFront
  · have h1 : IsSlot (w.tab.take (2 * wkFront)) j := by unfold IsSlot at h ⊢; rw [List.length_take]; lia
    rw [wkRest, ite_eq_left hj, take_putKA, drop_putKA_front hj, tab_put h1 (off_front S hj) (off_ans S j)]
    ac_rfl
  · have hj' := Nat.not_lt.mp hj
    have h1 : IsSlot (w.tab.drop (2 * wkFront)) (j - wkFront) := by unfold IsSlot at h ⊢; rw [List.length_drop]; lia
    rw [wkRest, ite_eq_right hj, take_putKA_back hj', drop_putKA hj', tab_put h1 (off_back S hj') (off_ans S j)]
    ac_rfl

theorem WkAcc.slot [XHost] {S : BitVec 64} {j : Nat} (ha : WkAcc S) (h : WkPlace j) :
    WrOK (S + wkOff j * 8#64 + 278921216#64) 8 ∧ WrOK (S + wkOff j * 8#64 + 278921224#64) 8 := by
  have hj2 : j < wkFront + wkArea := h
  by_cases hj : j < wkFront
  · exact tab_wr ha.1 (by lia) (off_front S hj) (off_ans S j)
  · exact tab_wr ha.2.1 (by lia) (off_back S (Nat.not_lt.mp hj)) (off_ans S j)

end ConLecheX86.Hand.Kept.WkTab
