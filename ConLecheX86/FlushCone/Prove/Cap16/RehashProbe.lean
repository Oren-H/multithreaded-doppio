import ConLecheX86.FlushCone.Prove.Cap16.RehashStep
import ConLecheX86.FlushCone.Prove.Cap16.RehashCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

/-- Two hot tables with the same `lg` have the same slot count (`n = 2 ^ lg`). -/
theorem hot_n_eq {t u : HotImg} (h : t.lg = u.lg) : t.n = u.n := by
  unfold HotImg.n; rw [h]

/-- A slot whose word is not zero holds a handle (`HotImg.slot` is the word's `toNat`). -/
theorem slot_ne_zero_of_beq {vs : List (BitVec 32)} {i : Nat} (h : (vs.getD i 0#32 == 0#32) = false) :
    (vs.getD i 0#32).toNat ≠ 0 := by
  intro h0
  have h0' : vs.getD i 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
  rw [h0'] at h
  exact absurd h (by decide)

/-- The 32-bit half of a register that holds a handle is the handle's literal. -/
theorem setWidth32_toNat {w : BitVec 64} {n : Nat} (hw : w.toNat = n) :
    BitVec.setWidth 32 w = BitVec.ofNat 32 n := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw]

/-- The count word after the machine's increment. -/
theorem ofNat64_succ (n : Nat) : BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.add_mod n 1 (2 ^ 64)

/-! The fields of a table after the machine's miss path, each by `rfl` (the forms `HotCells` reads). -/

theorem hput_base (t : HotImg) (i h : Nat) : (t.put i h).base = t.base := rfl
theorem hput_lg (t : HotImg) (i h : Nat) : (t.put i h).lg = t.lg := rfl
theorem hput_count (t : HotImg) (i h : Nat) : (t.put i h).count = t.count + 1 := rfl
theorem hput_limit (t : HotImg) (i h : Nat) : (t.put i h).limit = t.limit := rfl
theorem hput_slots (t : HotImg) (i h : Nat) :
    (t.put i h).slots = t.slots.set i (BitVec.ofNat 32 h) := rfl

variable [XHost]

end ConLecheX86.Prove.Cap16
