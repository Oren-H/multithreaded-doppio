import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.Bits
import AsmRead
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.GenFix

variable [XHost]

theorem tag8 {w : BitVec 64} {n : Nat} (h : fld w 0 8 = n) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [fld, Nat.pow_zero, Nat.div_one] at h
  omega

theorem n_pos (g : GenImg) : 0 < g.n := Nat.two_pow_pos _

theorem n_le (g : GenImg) (h : g.lg ≤ 56) : g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h

/-- The hash word the entry block computes, for the registers of `FixRegs`. -/
theorem h64_ok {v : Node} {rdi rsi rdx : BitVec 64} (hvar : genVar v = false) (htag : fld rdi 0 8 = tagOf v)
    (hrsi : rsi = genW1 v) (hrdx : rdx = genW3 v) :
    (rdx * 11400714819323198485#64 ^^^ rsi ^^^ BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 rdi))) *
      11400714819323198485#64 = genH64 v := by
  rw [hrsi, hrdx, tag8 htag, ← genH64_fix hvar]

/-- `rax` at the first probe: the byte offset of the home slot. -/
theorem rax_ok {v : Node} {g : GenImg} (h1 : 1 ≤ g.lg) (h2 : g.lg ≤ 56) :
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

theorem rax_ok' {v : Node} {g : GenImg} (h1 : 1 ≤ g.lg) (h2 : g.lg ≤ 56) :
    (genH64 v >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - g.lg)))))).toNat &&& 63) &&& 18446744073709551608#64).toNat =
      8 * g.walk (g.home v) 0 := by
  rw [rax_ok h1 h2, BitVec.toNat_ofNat]
  have hh := g.walk_lt (g.home v) 0
  have hn := n_le g h2
  omega

/-! ## Pure helpers of the probe region -/

omit [XHost] in
/-- The low half of a slot against `r10 = hash32 v`. -/
theorem low_eq {S : BitVec 64} {v : Node} (h : BitVec.setWidth 32 S = BitVec.setWidth 32 (BitVec.ofNat 64 (hash32 v))) :
    S.toNat % 2 ^ 32 = hash32 v := by
  have e := congrArg BitVec.toNat h
  have := hash32_lt v
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e
  omega

omit [XHost] in
theorem low_ne {S : BitVec 64} {v : Node}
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
/-- A node whose tag is that of a node with key word 3 has 4 words. -/
theorem words4_of_tag {v v' : Node} (hk : genKey3 v = true) (ht : tagOf v' = tagOf v) : v'.words = 4 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp only [genKey3, Bool.false_eq_true] at hk <;>
    rcases v' with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp_all [tagOf, Node.words]

omit [XHost] in
theorem genW3_of_not_key {v : Node} (h : genKey3 v = false) : genW3 v = 0#64 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [genKey3, genW3]

omit [XHost] in
theorem key3_of_r9 {v : Node} {r : BitVec 64} (hr : r = (if genKey3 v then BitVec.allOnes 64 else 0#64))
    (hnz : (r == 0#64) = false) : genKey3 v = true := by
  cases h : genKey3 v
  · rw [h] at hr; rw [hr] at hnz; simp at hnz
  · rfl

omit [XHost] in
theorem nokey3_of_r9 {v : Node} {r : BitVec 64} (hr : r = (if genKey3 v then BitVec.allOnes 64 else 0#64))
    (hz : r = 0#64) : genKey3 v = false := by
  cases h : genKey3 v
  · rfl
  · rw [h] at hr; rw [hr] at hz; exact absurd hz (by decide)

omit [XHost] in
theorem ofNat_shl32 (x : Nat) : BitVec.ofNat 64 x <<< 32 = BitVec.ofNat 64 (x * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] in
/-- The slot word the miss path writes: `top << 32 | hash32`. -/
theorem slot_or {v : Node} {h : Nat} (hh : h < 2 ^ 32) :
    BitVec.ofNat 64 h <<< 32 ||| BitVec.ofNat 64 (hash32 v) = slotWord v h := by
  have h1 := hash32_lt v
  rw [ofNat_shl32, BitVec.or_comm]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_or_high (by rw [BitVec.toNat_ofNat]; omega) hh, slotWord_toNat hh, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem freshW_cases {v : Node} (hf : genFixed v = true) {w : Nat} (hw : w ∈ freshW v) :
    w = 2 ∨ (w = 3 ∧ v.words = 4 ∧ genKey3 v = false) := by
  unfold freshW at hw
  rw [if_pos hf] at hw
  split at hw
  · rename_i h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, h.1, h.2⟩
  · simp only [List.mem_singleton] at hw
    exact Or.inl hw

omit [XHost] in
theorem gput_base (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).base = t.base := rfl
omit [XHost] in
theorem gput_lg (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).lg = t.lg := rfl
omit [XHost] in
theorem gput_count (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).count = t.count + 1 := rfl
omit [XHost] in
theorem gput_limit (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).limit = t.limit := rfl
omit [XHost] in
theorem gput_slots (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).slots = t.slots.set i w := rfl

end ConLecheX86.Prove.Store.GenFix
