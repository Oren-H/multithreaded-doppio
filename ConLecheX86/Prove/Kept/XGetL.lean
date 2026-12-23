import ConLecheX86.Prove.Kept.XGetC
import X86WP.Heap.FldSimp

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.XGet

/-! ## Lean-level lemmas of the X-map (no machine state) -/

namespace XL

/-- If every slot below `n` is occupied, the count is `n`. -/
theorem filter_range_all {p : Nat → Bool} {n : Nat} (h : ∀ i, i < n → p i = true) :
    ((List.range n).filter p).length = n := by
  rw [List.filter_eq_self.mpr]
  · exact List.length_range
  · intro a ha
    rw [List.mem_range] at ha
    exact h a ha

theorem home_lt (t : XImg) (h : Nat) (h2 : t.lg ≤ 31) : t.home h < t.n := by
  unfold XImg.home XImg.n
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have e : t.lg + (64 - t.lg) = 64 := by omega
  rw [e]
  exact BitVec.isLt _

theorem walk_zero (t : XImg) (h : Nat) (h2 : t.lg ≤ 31) : t.walk (t.home h) 0 = t.home h := by
  unfold XImg.walk
  rw [Nat.add_zero, Nat.mod_eq_of_lt (home_lt t h h2)]

theorem walk_lt (t : XImg) (y d : Nat) : t.walk y d < t.n := by
  unfold XImg.walk XImg.n
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem walk_succ (t : XImg) (y d : Nat) : t.walk y (d + 1) = (t.walk y d + 1) % t.n := by
  unfold XImg.walk
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- An empty slot is reachable from every slot: the table is never full (`count = occ ≤ limit < n`). -/
theorem exists_empty {t : XImg} (hok : XOK t) (y : Nat) :
    ∃ de, de < t.n ∧ t.slot (t.walk y de) = 0#64 := by
  have hn : 0 < t.n := Nat.two_pow_pos _
  obtain ⟨i, hi, hz⟩ : ∃ i, i < t.n ∧ t.slot i = 0#64 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ i, i < t.n → (t.slot i != 0#64) = true := by
      intro i hi
      have : t.slot i ≠ 0#64 := fun h0 => hno ⟨i, hi, h0⟩
      simpa using this
    have hocc : t.occ = t.n := filter_range_all hall
    have h1 := hok.count
    have h2 := hok.limit
    have h3 := hok.limit_lt
    omega
  refine ⟨(i + t.n - y % t.n) % t.n, Nat.mod_lt _ hn, ?_⟩
  unfold XImg.walk
  rw [Nat.add_mod_mod]
  have e : y + (i + t.n - y % t.n) = i + t.n * (y / t.n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod y t.n
    have := Nat.mod_lt y hn
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  exact hz

theorem findAux_miss (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) = 0#64) :
    t.findAux h (f + 1) d = none := by
  simp only [XImg.findAux, hz, ↓reduceIte]

theorem findAux_hit (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) = h) :
    t.findAux h (f + 1) d = some (t.walk (t.home h) d) := by
  simp only [XImg.findAux, hz, hl, ↓reduceIte]

theorem findAux_next (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) ≠ h) :
    t.findAux h (f + 1) d = t.findAux h f (d + 1) := by
  simp only [XImg.findAux, hz, hl, ↓reduceIte]

theorem get_none (t : XImg) {e : Bool} {f h : Nat} (hx : XImg.xslot e f = none) : t.get e f h = 0 := by
  unfold XImg.get; rw [hx]

theorem get_miss (t : XImg) {e : Bool} {f h k : Nat} (hx : XImg.xslot e f = some k) (hf : t.find h = none) :
    t.get e f h = 0 := by
  unfold XImg.get; rw [hx, hf]

theorem get_hit (t : XImg) {e : Bool} {f h k i : Nat} (hx : XImg.xslot e f = some k) (hf : t.find h = some i) :
    t.get e f h = t.recAt (hi32 (t.slot i)) k := by
  unfold XImg.get; rw [hx, hf]

theorem xslot_lt {e : Bool} {f k : Nat} (hx : XImg.xslot e f = some k) : k < 6 := by
  unfold XImg.xslot at hx
  iterate 5 (all_goals try split at hx)
  all_goals first | (cases hx; decide) | simp at hx

theorem ans_none {x : Args} (hx : XImg.xslot x.e x.f = none) : ans x = 0 := by
  unfold ans; rw [hx]

theorem ans_hit {x : Args} {k : Nat} (hx : XImg.xslot x.e x.f = some k)
    (hnz : x.t.get x.e x.f x.h ≠ 0) : ans x = x.t.get x.e x.f x.h := by
  unfold ans; rw [hx]; simp only [hnz, ↓reduceIte, ne_eq, not_false_eq_true]

/-- A kept pair whose X-record slot is `0`, inside a phase: the answer is the phase memo's. -/
theorem ans_phase {x : Args} {k : Nat} (hx : XImg.xslot x.e x.f = some k)
    (hz : x.t.get x.e x.f x.h = 0) (hn : x.n ≠ 0) : ans x = x.l.get k x.h := by
  unfold ans; rw [hx]; simp [hz, hn]

/-- A kept pair whose X-record slot is `0`, outside a phase (`S_OVL_N = 0`): the answer is `0`. -/
theorem ans_out {x : Args} {k : Nat} (hx : XImg.xslot x.e x.f = some k)
    (hz : x.t.get x.e x.f x.h = 0) (hn : x.n = 0) : ans x = 0 := by
  unfold ans; rw [hx]; simp only [hz, hn, ↓reduceIte, ne_eq, not_true_eq_false]

end XL

/-! ## Word arithmetic in the forms the stepper leaves -/

namespace XB

/-- A contiguous mask `(2^k - 1) << lo` keeps the field `[lo, lo+k)`. -/
theorem and_mask (z lo k : Nat) : z &&& ((2 ^ k - 1) <<< lo) = z / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ i
  · have e : lo + (i - lo) = i := by omega
    simp only [ge_iff_le, h, decide_true, Bool.true_and, e]
    exact Bool.and_comm _ _
  · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.and_false]

theorem e_false {e : Bool} (h : BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) = 0#8) : e = false := by
  cases e
  · rfl
  · exact absurd h (by decide)

theorem e_true {e : Bool} (h : (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) == 0#8) = false) : e = true := by
  cases e
  · exact absurd h (by decide)
  · rfl

theorem f_eq {r : BitVec 64} {f c : Nat} (hsi : r.toNat % 2 ^ 32 = f)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 c) (hc : c < 2 ^ 32) : f = c := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

theorem f_ne {r : BitVec 64} {f c : Nat} (hsi : r.toNat % 2 ^ 32 = f)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) (hc : c < 2 ^ 32) : f ≠ c := by
  intro hfc
  have e : BitVec.setWidth 32 r = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e] at h
  simp at h

/-- The shift count `movzbl 568(%r14), %ecx; shrq %cl, %rax` reads from the cell `61 - lg`. -/
theorem shamt61 {lg : Nat} (h2 : lg ≤ 31) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
      (BitVec.ofNat 64 (61 - lg)))))).toNat &&& 63 = 61 - lg := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `andq $-8`. -/
theorem and_m8_toNat (y : BitVec 64) : (y &&& 18446744073709551608#64).toNat = 8 * (y.toNat / 8) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551608#64).toNat = (2 ^ 61 - 1) <<< 3 := by decide
  rw [hm, and_mask]
  have := y.isLt
  omega

/-- The home slot's byte offset, as the find block computes it. -/
theorem rax0 (t : XImg) {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 31) :
    (((11400714819323198485#64 * r) >>> ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 8 (BitVec.ofNat 64 (61 - t.lg)))))).toNat &&& 63)) &&& 18446744073709551608#64).toNat =
      8 * t.walk (t.home h) 0 := by
  rw [shamt61 h2, XL.walk_zero t h h2]
  have hrv : r = BitVec.ofNat 64 h := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hr]; have := r.isLt; omega
  subst hrv
  unfold XImg.home
  rw [and_m8_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e : 2 ^ (61 - t.lg) * 8 = 2 ^ (64 - t.lg) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    congr 1
    omega
  rw [e]
  rfl

/-- The probe's step: `addq $8, %rax; andq 560(%r14), %rax` (the mask cell `(n-1)*8`). -/
theorem wrap8 (t : XImg) {r : BitVec 64} {i : Nat} (hr : r.toNat = 8 * i) (hi : i < t.n) (hlg : t.lg ≤ 31) :
    ((r + 8#64) &&& BitVec.ofNat 64 ((t.n - 1) * 8)).toNat = 8 * ((i + 1) % t.n) := by
  have hn : t.n = 2 ^ t.lg := rfl
  have hpow : 2 ^ t.lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hlg
  have hpos : 1 ≤ 2 ^ t.lg := Nat.one_le_two_pow
  rw [hn] at hi ⊢
  rw [BitVec.toNat_and, BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : (8 * i + 8 % 2 ^ 64) % 2 ^ 64 = 8 * (i + 1) := by omega
  have e2 : (2 ^ t.lg - 1) * 8 % 2 ^ 64 = (2 ^ t.lg - 1) <<< 3 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [e1, e2, and_mask]
  have e3 : 8 * (i + 1) / 2 ^ 3 = i + 1 := by omega
  rw [e3, Nat.mul_comm]

theorem ne_of_beq0 {v : BitVec 64} (h : (v == 0#64) = false) : v ≠ 0#64 := by
  intro h0; rw [h0] at h; exact absurd h (by decide)

theorem lo32_of_eq {v r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (he : BitVec.setWidth 32 v = BitVec.setWidth 32 r) : lo32 v = h := by
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
  simp only [lo32, X86WP.Heap.fld, Nat.pow_zero, Nat.div_one]
  omega

theorem lo32_of_ne {v r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (he : (BitVec.setWidth 32 v == BitVec.setWidth 32 r) = false) : lo32 v ≠ h := by
  intro hl
  have e : BitVec.setWidth 32 v = BitVec.setWidth 32 r := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    simp only [lo32, X86WP.Heap.fld, Nat.pow_zero, Nat.div_one] at hl
    omega
  rw [e] at he
  simp at he

theorem hi32_eq (v : BitVec 64) : hi32 v = v.toNat / 2 ^ 32 := by
  simp only [hi32, X86WP.Heap.fld]
  have := v.isLt
  omega

theorem rec_addr {b v : BitVec 64} (hX : v.toNat / 2 ^ 32 < 2 ^ 30)
    (hb : b.toNat + 16 * (v.toNat / 2 ^ 32) < 2 ^ 64) :
    (b + v >>> 32 <<< 4).toNat = b.toNat + 16 * (v.toNat / 2 ^ 32) := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  generalize v.toNat / 2 ^ 32 = X at hX hb ⊢
  omega

theorem rec_off {A b r : BitVec 64} {X kk : Nat} (hA : A.toNat = b.toNat + 16 * X) (hr : r.toNat = kk)
    (hk : kk < 4) (hb : b.toNat + 16 * X + 16 ≤ 2 ^ 64) :
    (A + r * 4#64 - b).toNat = 16 * X + 4 * kk := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, hA, hr, BitVec.toNat_ofNat]
  omega

/-- The `u32` the load returns is field `[32 (k % 2), +32)` of word `2X + k/2`. -/
theorem rec_val (ws : List (BitVec 64)) (X kk : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((16 * X + 4 * kk) / 8) 0#64 >>>
      (8 * ((16 * X + 4 * kk) % 8))))).toNat =
      X86WP.Heap.fld (ws.getD (2 * X + kk / 2) 0#64).toNat (32 * (kk % 2)) 32 := by
  have e1 : (16 * X + 4 * kk) / 8 = 2 * X + kk / 2 := by omega
  have e2 : 8 * ((16 * X + 4 * kk) % 8) = 32 * (kk % 2) := by omega
  rw [e1, e2]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, X86WP.Heap.fld, Nat.shiftRight_eq_div_pow]
  omega

theorem rec_addr32 {b v : BitVec 64} (hX : v.toNat / 2 ^ 32 < 2 ^ 30)
    (hb : b.toNat + 32 * (v.toNat / 2 ^ 32) < 2 ^ 64) :
    (b + v >>> 32 <<< 5).toNat = b.toNat + 32 * (v.toNat / 2 ^ 32) := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  generalize v.toNat / 2 ^ 32 = X at hX hb ⊢
  omega

/-- The byte offset of `(%rdx,%r9,4)` inside a 32-byte record. -/
theorem rec_off32 {A b r : BitVec 64} {X kk : Nat} (hA : A.toNat = b.toNat + 32 * X) (hr : r.toNat = kk)
    (hk : kk < 8) (hb : b.toNat + 32 * X + 32 ≤ 2 ^ 64) :
    (A + r * 4#64 - b).toNat = 32 * X + 4 * kk := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, hA, hr, BitVec.toNat_ofNat]
  omega

/-- The `u32` the load returns is field `[32 (k % 2), +32)` of word `4X + k/2` (32-byte records). -/
theorem rec_val32 (ws : List (BitVec 64)) (X kk : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((32 * X + 4 * kk) / 8) 0#64 >>>
      (8 * ((32 * X + 4 * kk) % 8))))).toNat =
      X86WP.Heap.fld (ws.getD (4 * X + kk / 2) 0#64).toNat (32 * (kk % 2)) 32 := by
  have e1 : (32 * X + 4 * kk) / 8 = 4 * X + kk / 2 := by omega
  have e2 : 8 * ((32 * X + 4 * kk) % 8) = 32 * (kk % 2) := by omega
  rw [e1, e2]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, X86WP.Heap.fld, Nat.shiftRight_eq_div_pow]
  omega

/-- `cmpq $0, 536(%r14); jne` NOT taken: the overlay count is `0`. The bound is `xGetC.args`' last
conjunct; without it the cell cannot tell `n` from `n % 2 ^ 64`. -/
theorem ovl_zero {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat] at e
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at e
  omega

/-- `cmpq $0, 536(%r14); jne` TAKEN: the overlay count is not `0`. -/
theorem ovl_ne {n : Nat} (h : (BitVec.ofNat 64 n == 0#64) = false) : n ≠ 0 := by
  intro h0
  rw [h0] at h
  simp at h

/-- `testl %eax, %eax; je` NOT taken: the `u32` is not `0`. -/
theorem lo32_ne_zero {u : BitVec 64} (h : (BitVec.setWidth 32 u == 0#32) = false) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 u)).toNat ≠ 0 := by
  intro h0
  have e : BitVec.setWidth 32 u = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    show u.toNat % 2 ^ 32 = 0
    simp only [BitVec.toNat_setWidth] at h0
    omega
  rw [e] at h
  simp at h

/-- `testl %eax, %eax; je` TAKEN: the `u32` is `0`. -/
theorem lo32_eq_zero {u : BitVec 64} (h : BitVec.setWidth 32 u = 0#32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 u)).toNat = 0 := by
  rw [h]
  simp

end XB

end ConLecheX86.Prove.Kept.XGet
