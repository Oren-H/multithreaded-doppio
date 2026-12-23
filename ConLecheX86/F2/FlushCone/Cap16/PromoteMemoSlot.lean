import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoT
import ConLecheX86.Prove.F5c.ILPGoOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (kILP WalkCells)
open ConLecheX86.Prove.F5c.ILPGo.Out (SlotRest slot_cells slot_join)

namespace ConLecheX86.F2.Prove.Cap16

/-- The area slot of a key: kind 14, at the key's hash. -/
def promoSlot (key : BitVec 64) : Nat := kslot kILP (slotOf key)

theorem promoSlot_eq (key : BitVec 64) : promoSlot key = 14 * 65536 + slotOf key := rfl

/-- **The text's slot address is the area's byte `16 * promoSlot key`.** -/
theorem promoSlot_addr (wb key : BitVec 64) :
    wb + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + 14680064#64 =
      wb + BitVec.ofNat 64 (16 * promoSlot key) := by
  have hs : slotOf key < 65536 := slotOf_lt key
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [LiftGo.and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show slotOf key = (key * WHC).toNat / 2 ^ 48 from rfl, show WHC = 11400714819323198485#64 from rfl,
      BitVec.mul_comm, Nat.div_div_eq_div_mul]
  rw [promoSlot_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The slot's two words lie inside the area. -/
theorem promoSlot_lt {ws : List (BitVec 64)} (hlen : ws.length = aWords) (key : BitVec 64) :
    2 * promoSlot key + 1 < ws.length := by
  have hs : slotOf key < 65536 := slotOf_lt key
  rw [hlen, promoSlot_eq]
  show _ < 16 * 2 ^ 17
  omega

variable [XHost]

/-- The slot's 16 bytes may be written. -/
theorem promoSlot_acc {wb A key : BitVec 64} (h : WrOK wb (8 * aWords))
    (hA : A = wb + BitVec.ofNat 64 (16 * promoSlot key)) : WrOK A 16 := by
  have hs : slotOf key < 65536 := slotOf_lt key
  rw [hA]
  refine h.sub _ _ ?_
  rw [promoSlot_eq]
  show _ ≤ 8 * (16 * 2 ^ 17)
  omega

/-- **The family's cells with one slot taken out.** -/
theorem memT_slot (V : Tables2) (src : Store) (gen : BitVec 32) (wb S : BitVec 64) (vi : V.Img)
    {ws : List (BitVec 64)} (hlen : ws.length = aWords) {A key : BitVec 64}
    (hA : A = wb + BitVec.ofNat 64 (16 * promoSlot key)) :
    (memT V src gen wb).cells S (vi, ws) =
      (((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wb) ∗ (A ↦₆₄ wKey ws (promoSlot key)) ∗
        ((A + 8#64) ↦₃₂ wGen ws (promoSlot key)) ∗ ((A + 12#64) ↦₃₂ wRes ws (promoSlot key)) ∗
        SlotRest wb ws (promoSlot key) ∗ V.cells S vi) := by
  show V.cells S vi ∗ ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wb) ∗ (wb ↦₆₄* ws) = _
  rw [slot_cells wb A ws _ hA (promoSlot_lt hlen key)]
  ac_rfl

/-- **The slot given back after the put**: the three stores of the exit give the family's cells at `wPut`. -/
theorem memT_slot_put (V : Tables2) (src : Store) (gen : BitVec 32) (wb S : BitVec 64) (vi : V.Img)
    {ws : List (BitVec 64)} (hlen : ws.length = aWords) {A key : BitVec 64}
    (hA : A = wb + BitVec.ofNat 64 (16 * promoSlot key)) (res : BitVec 32) :
    (((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wb) ∗ (A ↦₆₄ key) ∗ ((A + 8#64) ↦₃₂ gen) ∗ ((A + 12#64) ↦₃₂ res) ∗
        SlotRest wb ws (promoSlot key) ∗ V.cells S vi) =
      (memT V src gen wb).cells S (vi, wPut ws (promoSlot key) key gen res) := by
  show _ = V.cells S vi ∗ ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wb) ∗ (wb ↦₆₄* wPut ws (promoSlot key) key gen res)
  rw [← slot_join wb A ws _ hA (promoSlot_lt hlen key)]
  ac_rfl

/-- **A hit at the key's slot** is a right entry. -/
theorem memT_hit {V : Tables2} {src : Store} {gen : BitVec 32} {wb : BitVec 64} {st : Store} {img : StoreImg2}
    {vi : V.Img} {ws : List (BitVec 64)} (hv : (memT V src gen wb).ok st img (vi, ws)) {key : BitVec 64}
    (hk : wKey ws (promoSlot key) = key) (hg : wGen ws (promoSlot key) = gen) :
    PromoEnt src st key (wRes ws (promoSlot key)) := memT_ok_hit hv (slotOf_lt key) hk hg

/-- **A right entry put at the key's slot** keeps the family's predicate. -/
theorem memT_put {V : Tables2} {src : Store} {gen : BitVec 32} {wb : BitVec 64} {st : Store} {img : StoreImg2}
    {vi : V.Img} {ws : List (BitVec 64)} (hv : (memT V src gen wb).ok st img (vi, ws)) {key : BitVec 64}
    {res : BitVec 32} (he : PromoEnt src st key res) :
    (memT V src gen wb).ok st img (vi, wPut ws (promoSlot key) key gen res) := memT_ok_put hv (slotOf_lt key) he

end ConLecheX86.F2.Prove.Cap16
