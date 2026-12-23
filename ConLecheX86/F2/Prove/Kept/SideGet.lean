import ConLecheX86.Prove.Kept.XGetL
import ConLecheX86.F2.Prove.Kept.SidePut

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX)

namespace ConLecheX86.F2.Prove.Kept.SideGet

theorem slot_SX (m : SideImg) (i : Nat) : (SX m).slot i = m.slot i := rfl
theorem home_SX (m : SideImg) (h : Nat) : (SX m).home h = m.home h := rfl
theorem walk_SX (m : SideImg) (y d : Nat) : (SX m).walk y d = m.walk y d := rfl

/-- The low half as the X-map reads it is the side table's key. -/
theorem lo32_key (m : SideImg) (i : Nat) : lo32 ((SX m).slot i) = m.key i := by
  simp only [lo32, X86WP.Heap.fld, SideImg.key, slot_SX, Nat.pow_zero, Nat.div_one]

/-- The high half as the X-map reads it is the side table's value. -/
theorem hi32_val (m : SideImg) (i : Nat) : ((SX m).slot i).toNat / 2 ^ 32 = m.val i := rfl

theorem lo32_slot (m : SideImg) (i : Nat) : lo32 (m.slot i) = m.key i := lo32_key m i

theorem zero_eq : (0 : BitVec 64) = 0#64 := rfl

/-- The side table's probe is the X-map's probe of its `SX` image. -/
theorem findAux_SX (m : SideImg) (h : Nat) : ∀ f d, m.findAux h f d = (SX m).findAux h f d
  | 0, _ => rfl
  | f + 1, d => by
    simp only [SideImg.findAux, XImg.findAux, walk_SX, home_SX, slot_SX, lo32_slot, zero_eq,
      findAux_SX m h f (d + 1)]

theorem find_SX (m : SideImg) (h : Nat) : m.find h = (SX m).find h := findAux_SX m h m.n 0

/-- `get` on a miss of the probe. -/
theorem get_none {m : SideImg} {h : Nat} (hf : (SX m).find h = none) : m.get h = 0 := by
  unfold SideImg.get; rw [find_SX, hf]

/-- `get` on a hit of the probe. -/
theorem get_some {m : SideImg} {h i : Nat} (hf : (SX m).find h = some i) : m.get h = m.val i := by
  unfold SideImg.get; rw [find_SX, hf]

end ConLecheX86.F2.Prove.Kept.SideGet
