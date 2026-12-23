import ConLecheX86.Prove.Store.Views
import X86WP.Rules.Int2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.Store.HomeRange

/-- The inverse of `HC` modulo `2^64` (`HC` is odd). -/
def HCinv : BitVec 64 := 17428512612931826493#64

theorem HC_mul_HCinv : HC * HCinv = 1#64 := by
  unfold HC HCinv
  decide

/-- The key whose home in `t` is the start `(HC * k) * limit / 2^64`. -/
def rangeKey (t : HotImg) (k : BitVec 64) : BitVec 64 :=
  HCinv * BitVec.ofNat 64 ((HC * k).toNat * t.limit / t.n)

/-- The app nodes' keys of a table whose homes start in its first `limit` slots. -/
def keyAppL (t : HotImg) (v : Node) : Option (BitVec 64) := (keyApp v).map (rangeKey t)

theorem keyAppL_eq {t : HotImg} {v : Node} {k : BitVec 64} (h : keyApp v = some k) :
    keyAppL t v = some (rangeKey t k) := by
  unfold keyAppL
  rw [h]
  rfl

theorem keyAppL_isSome {t : HotImg} {v : Node} : (keyAppL t v).isSome = (keyApp v).isSome := by
  unfold keyAppL
  cases keyApp v <;> rfl

/-- **The home of the range key is the machine's start**: `(HC * k) * limit / 2^64`. -/
theorem home_rangeKey (t : HotImg) (k : BitVec 64) (hlim : t.limit ≤ t.n) (hlg : t.lg ≤ 56) :
    t.home (rangeKey t k) = (HC * k).toNat * t.limit / 2 ^ 64 := by
  have hn : t.n = 2 ^ t.lg := rfl
  have hk := (HC * k).isLt
  have e : 2 ^ 64 = 2 ^ t.lg * 2 ^ (64 - t.lg) := by rw [← Nat.pow_add]; congr 1; omega
  have hX : (HC * k).toNat * t.limit / t.n < 2 ^ 64 := by
    have hpos : 0 < t.n := Nat.two_pow_pos _
    have h1 : (HC * k).toNat * t.limit / t.n ≤ (HC * k).toNat := by
      apply Nat.div_le_of_le_mul
      calc (HC * k).toNat * t.limit ≤ (HC * k).toNat * t.n := Nat.mul_le_mul_left _ hlim
        _ = t.n * (HC * k).toNat := Nat.mul_comm _ _
    omega
  have hmul : HC * rangeKey t k = BitVec.ofNat 64 ((HC * k).toNat * t.limit / t.n) := by
    unfold rangeKey
    rw [← BitVec.mul_assoc, HC_mul_HCinv, BitVec.one_mul]
  unfold HotImg.home
  rw [hmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX, Nat.div_div_eq_div_mul, hn, ← e]

/-- **The machine's home of a table whose start cell holds its limit**: the high half of the `mulq` of `HC * k`
by the limit is the home of the range key. -/
theorem home_rdx_limit (t : HotImg) (k : BitVec 64) (hlim : t.limit ≤ t.n) (hlg : t.lg ≤ 56) :
    (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * k) * (BitVec.ofNat 64 t.limit).unsigned) >>> 64)).toNat
      = t.home (rangeKey t k) := by
  rw [X86WP.mul_hi_eq, home_rangeKey t k hlim hlg]
  unfold HC
  have hn : t.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hlg
  have hl : t.limit < 2 ^ 64 := by omega
  have hk := (11400714819323198485#64 * k).isLt
  have hm : (11400714819323198485#64 * k).toNat * t.limit < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_le hk (by omega) (by decide)
  have hd : (11400714819323198485#64 * k).toNat * t.limit / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 hm
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hd]

/-- **The machine's byte offset of the home**: four times the high half of the `mulq` (`leaq 0(,%rdx,4)`). -/
theorem home_rdx4_limit (t : HotImg) (k : BitVec 64) (hlim : t.limit ≤ t.n) (hlg : t.lg ≤ 56) :
    ((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * k) * (BitVec.ofNat 64 t.limit).unsigned) >>> 64))
      * 4#64).toNat = 4 * t.home (rangeKey t k) := by
  rw [BitVec.toNat_mul, home_rdx_limit t k hlim hlg]
  have hb : t.home (rangeKey t k) ≤ 2 ^ 56 := by
    rw [home_rangeKey t k hlim hlg]
    have hn : t.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hlg
    have hk := (HC * k).isLt
    have h1 : (HC * k).toNat * t.limit ≤ 2 ^ 64 * t.limit := Nat.mul_le_mul_right _ (Nat.le_of_lt hk)
    have h2 : (HC * k).toNat * t.limit / 2 ^ 64 ≤ t.limit := Nat.div_le_of_le_mul h1
    omega
  simp only [BitVec.toNat_ofNat]
  omega

theorem keyAppL_none {t : HotImg} {v : Node} (h : keyApp v = none) : keyAppL t v = none := by
  unfold keyAppL
  rw [h]
  rfl

theorem keyApp_isSome_of_L {t : HotImg} {v : Node} (h : (keyAppL t v).isSome = true) : (keyApp v).isSome = true :=
  keyAppL_isSome.symm.trans h

end ConLecheX86.Hand.Prove.Store.HomeRange
