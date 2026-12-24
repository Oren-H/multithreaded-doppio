import ConLecheX86.Prove.F5c.ILPGoFacts
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPGo.Out

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

/-! ## The slot of kind 14 as three cells -/

/-- The area words outside slot `j`. -/
def SlotRest (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) : SepProp :=
  (a ↦₆₄* ws.take (2 * j)) ∗ ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2))

theorem lo32_eq (v : BitVec 64) : v.setWidth 32 = v.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem hi32_eq (v : BitVec 64) : (v >>> 32).setWidth 32 = v.extractLsb' 32 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

theorem drop_getD {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The slot `j` of the area at the address `A`** (`A = a + 16 j`): the key, the stamp, the result, the rest. -/
theorem slot_cells (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = ((A ↦₆₄ wKey ws j) ∗ (((A + 8#64) ↦₃₂ wGen ws j) ∗
      (((A + 12#64) ↦₃₂ wRes ws j) ∗ SlotRest a ws j))) := by
  subst hA
  rw [words_cell a ws (2 * j) (by lia), show 8 * (2 * j) = 16 * j by lia, drop_getD (by lia),
    pointsToWords64_cons, pointsTo64_halves (a + BitVec.ofNat 64 (16 * j) + 8#64)]
  rw [show wKey ws j = ws.getD (2 * j) 0#64 from rfl, show wGen ws j = (ws.getD (2 * j + 1) 0#64).setWidth 32 from rfl,
    show wRes ws j = ((ws.getD (2 * j + 1) 0#64) >>> 32).setWidth 32 from rfl, lo32_eq, hi32_eq]
  have e12 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 4#64 = a + BitVec.ofNat 64 (16 * j) + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 8#64 = a + BitVec.ofNat 64 (16 * j) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e12, e16, show 2 * j + 1 + 1 = 2 * j + 2 by lia]
  show _ = _ ∗ (_ ∗ (_ ∗ ((a ↦₆₄* ws.take (2 * j)) ∗
    ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2)))))
  rw [sepConj_assoc, sepConj_left_comm (a ↦₆₄* ws.take (2 * j)), sepConj_left_comm (a ↦₆₄* ws.take (2 * j))]

theorem take_set_ge {α : Type} (l : List α) {i n : Nat} (h : n ≤ i) (v : α) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem (by simp only [List.length_take, List.length_set])
  intro m h1 h2
  simp only [List.length_take, List.length_set] at h1
  simp only [List.getElem_take, List.getElem_set]
  split <;> first | lia | rfl

theorem drop_set_lt {α : Type} (l : List α) {i n : Nat} (h : i < n) (v : α) :
    (l.set i v).drop n = l.drop n := by
  apply List.ext_getElem (by simp only [List.length_drop, List.length_set])
  intro m h1 h2
  simp only [List.getElem_drop, List.getElem_set]
  split <;> first | lia | rfl

theorem slotRest_wPut (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (g r : BitVec 32) :
    SlotRest a (wPut ws j key g r) j = SlotRest a ws j := by
  unfold SlotRest wPut
  simp only
  rw [take_set_ge _ (by lia), take_set_ge _ (by lia), take_set_ge _ (by lia),
    drop_set_lt _ (by lia), drop_set_lt _ (by lia), drop_set_lt _ (by lia)]

/-- **A put folded back**: the three cells after the text's three stores, with the rest, are the area after
`wPut`. -/
theorem slot_join (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) (key : BitVec 64) (g r : BitVec 32) :
    ((A ↦₆₄ key) ∗ (((A + 8#64) ↦₃₂ g) ∗ (((A + 12#64) ↦₃₂ r) ∗ SlotRest a ws j))) =
      (a ↦₆₄* wPut ws j key g r) := by
  have hl : 2 * j + 1 < (wPut ws j key g r).length := by rw [length_wPut]; exact hj
  rw [slot_cells a A _ j hA hl, slotRest_wPut a ws j, wKey_wPut_same _ _ _ _ _ hj, wGen_wPut_same _ _ _ _ _ hj,
    wRes_wPut_same _ _ _ _ _ hj]

/-! ## The frame and the memory at the cut, from the block's own stack pointer -/

/-- The frame's addresses from the block's stack pointer `r` (= the entry's `- 56`). -/
theorem fr_addr {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 56) :
    t = r + 56#64 ∧ t - 8#64 = r + 48#64 ∧ t - 16#64 = r + 40#64 ∧ t - 24#64 = r + 32#64 ∧
      t - 32#64 = r + 24#64 ∧ t - 40#64 = r + 16#64 ∧ t - 48#64 = r + 8#64 ∧ t - 56#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The frame's 56 bytes as seven 8-byte regions. -/
theorem region7 (r : BitVec 64) :
    memRegion r 56 = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
      (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗ memRegion (r + 48#64) 8))))) := by
  have e : ∀ (a : BitVec 64) (n : Nat), n + 8 ≤ 2 ^ 64 →
      memRegion a (8 + n) = memRegion a 8 ∗ memRegion (a + 8#64) n := fun a n h => memRegion_split a 8 n (by lia)
  have a16 : r + 8#64 + 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : r + 16#64 + 8#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : r + 24#64 + 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a40 : r + 32#64 + 8#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a48 : r + 40#64 + 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  calc memRegion r 56 = memRegion r (8 + 48) := rfl
    _ = memRegion r 8 ∗ memRegion (r + 8#64) (8 + 40) := e r 48 (by lia)
    _ = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) (8 + 32)) := by
      rw [e _ 40 (by lia), a16]
    _ = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) (8 + 24))) := by
      rw [e (r + 16#64) 32 (by lia), a24]
    _ = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
          (memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) (8 + 16)))) := by
      rw [e (r + 24#64) 24 (by lia), a32]
    _ = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
          (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) (8 + 8))))) := by
      rw [e (r + 32#64) 16 (by lia), a40]
    _ = _ := by rw [e (r + 40#64) 8 (by lia), a48]

end ConLecheX86.Prove.F5c.ILPGo.Out

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo.Out

variable [XHost]

theorem Out.wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

end ConLecheX86.Prove.F5c.ILPGo
