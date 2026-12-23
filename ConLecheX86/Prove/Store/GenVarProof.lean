import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import AsmRead
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.GenVar

variable [XHost]

/-! ## Word indices in the forms the stepper leaves -/

theorem idx_off (b y z : BitVec 64) : b + y + z - b = y + z := by
  rw [BitVec.add_assoc, BitVec.add_comm b, BitVec.add_sub_cancel]

theorem n_pos (g : GenImg) : 0 < g.n := Nat.two_pow_pos _

theorem n_le (g : GenImg) (h : g.lg ≤ 56) : g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h

/-- `rax` at the first probe: the byte offset of the home slot. -/
theorem rax0_ok {v : Node} {g : GenImg} (h1 : 1 ≤ g.lg) (h2 : g.lg ≤ 56) :
    genH64 v >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - g.lg)))))).toNat &&& 63) &&& 18446744073709551608#64 =
      BitVec.ofNat 64 (8 * g.walk (g.home v) 0) := by
  rw [shamt8 h1 h2]
  apply BitVec.eq_of_toNat_eq
  rw [home8 g v h1 h2, BitVec.toNat_ofNat]
  have hh := g.home_lt v h1 h2
  have hn := n_le g h2
  show 8 * g.home v = 8 * ((g.home v + 0) % g.n) % 2 ^ 64
  rw [Nat.add_zero, Nat.mod_eq_of_lt hh]
  omega

/-! ## Pure helpers of the probe and compare regions -/

omit [XHost] in
theorem low_eqV {S : BitVec 64} {v : Node}
    (h : BitVec.setWidth 32 S = BitVec.setWidth 32 (BitVec.ofNat 64 (hash32 v))) :
    S.toNat % 2 ^ 32 = hash32 v := by
  have e := congrArg BitVec.toNat h
  have := hash32_lt v
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e
  omega

omit [XHost] in
theorem low_neV {S : BitVec 64} {v : Node}
    (h : (BitVec.setWidth 32 S == BitVec.setWidth 32 (BitVec.ofNat 64 (hash32 v))) = false) :
    S.toNat % 2 ^ 32 ≠ hash32 v := by
  intro he
  have e : BitVec.setWidth 32 S = BitVec.setWidth 32 (BitVec.ofNat 64 (hash32 v)) := by
    apply BitVec.eq_of_toNat_eq
    have := hash32_lt v
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e] at h
  simp at h

omit [XHost] in
theorem ofNat_shl32V (x : Nat) : BitVec.ofNat 64 x <<< 32 = BitVec.ofNat 64 (x * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] in
/-- The slot word the miss path writes: `top << 32 | hash32`. -/
theorem slot_orV {v : Node} {h : Nat} (hh : h < 2 ^ 32) :
    BitVec.ofNat 64 h <<< 32 ||| BitVec.ofNat 64 (hash32 v) = slotWord v h := by
  have h1 := hash32_lt v
  rw [ofNat_shl32V, BitVec.or_comm]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_or_high (by rw [BitVec.toNat_ofNat]; omega) hh, slotWord_toNat hh, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem rax32V {w : BitVec 64} (h : w.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = w.toNat := by
  simp only [BitVec.toNat_setWidth]
  omega

omit [XHost] in
theorem setWidth32_ofNatV {n : Nat} (h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem gput_baseV (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).base = t.base := rfl
omit [XHost] in
theorem gput_lgV (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).lg = t.lg := rfl
omit [XHost] in
theorem gput_countV (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).count = t.count + 1 := rfl
omit [XHost] in
theorem gput_limitV (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).limit = t.limit := rfl
omit [XHost] in
theorem gput_slotsV (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).slots = t.slots.set i w := rfl

end ConLecheX86.Prove.Store.GenVar
