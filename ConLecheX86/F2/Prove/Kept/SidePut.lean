import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Kept.XPutFind

open Kraken.X64

open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept

def SX (m : SideImg) : XImg :=
  { mbase := m.base, lg := m.lg, count := m.count, limit := m.limit, slots := m.slots, rbase := 0, top := 1,
    recs := [], rlim := 1 }

/-- The word a put stores: the key in the low half, the value's low 32 bits in the high half. -/
def sideWord (h v : Nat) : BitVec 64 := BitVec.ofNat 64 (h + 2 ^ 32 * (v % 2 ^ 32))

/-- **A side table after the put of `h ↦ v`**: the probe stops at the key's slot (overwritten) or at the empty
slot ending its chain; there a new slot is written and the count goes one up only while `count < limit`; else
nothing is written (`jae kr_type_put__t1done`, `jae kr_wcore_put__done`). -/
def sidePut (m : SideImg) (h v : Nat) : SideImg :=
  if m.slot ((SX m).stop h) ≠ 0#64 then { m with slots := m.slots.set ((SX m).stop h) (sideWord h v) }
  else if m.count < m.limit then
    { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := m.count + 1 }
  else m

namespace SP

/-- An empty slot is reachable from every slot: a side table is never full (`count = occ ≤ limit < n`). -/
theorem exists_empty {m : SideImg} (hok : SideOK m) (y : Nat) :
    ∃ de, de < (SX m).n ∧ (SX m).slot ((SX m).walk y de) = 0#64 := by
  have hn : 0 < (SX m).n := Nat.two_pow_pos _
  obtain ⟨i, hi, hz⟩ : ∃ i, i < (SX m).n ∧ (SX m).slot i = 0#64 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ i, i < (SX m).n → ((SX m).slot i != 0#64) = true := by
      intro i hi
      have : (SX m).slot i ≠ 0#64 := fun h0 => hno ⟨i, hi, h0⟩
      simpa using this
    have hocc : (SX m).occ = (SX m).n := XGet.XL.filter_range_all hall
    have h1 := hok.count
    have h2 := hok.limit
    have h3 := hok.limit_lt
    have e1 : (SX m).occ = m.occ := rfl
    have e2 : (SX m).n = m.n := rfl
    omega
  refine ⟨(i + (SX m).n - y % (SX m).n) % (SX m).n, Nat.mod_lt _ hn, ?_⟩
  unfold XImg.walk
  rw [Nat.add_mod_mod]
  have e : y + (i + (SX m).n - y % (SX m).n) = i + (SX m).n * (y / (SX m).n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod y (SX m).n
    have := Nat.mod_lt y hn
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  exact hz

theorem sidePut_full (m : SideImg) {h v : Nat} (hz : m.slot ((SX m).stop h) = 0#64) (hc : ¬ m.count < m.limit) :
    sidePut m h v = m := by
  simp only [sidePut, hz, ne_eq, not_true_eq_false, ↓reduceIte, hc]

theorem sidePut_hit (m : SideImg) {h v : Nat} (hnz : m.slot ((SX m).stop h) ≠ 0#64) :
    sidePut m h v = { m with slots := m.slots.set ((SX m).stop h) (sideWord h v) } := by
  simp only [sidePut, ne_eq, hnz, not_false_eq_true, ↓reduceIte]

theorem sidePut_new (m : SideImg) {h v : Nat} (hz : m.slot ((SX m).stop h) = 0#64) (hc : m.count < m.limit) :
    sidePut m h v = { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := m.count + 1 } := by
  simp only [sidePut, hz, ne_eq, not_true_eq_false, ↓reduceIte, hc]

/-- The stored word: `movl %esi, %edx; shlq $32, %rdx; orq %rdi, %rdx`. -/
theorem word_val {r d : BitVec 64} {h v : Nat} (hd : d.toNat = h) (hh : h < 2 ^ 32) (hr : r.toNat % 2 ^ 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r) <<< 32 ||| d) = sideWord h v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hd, Nat.shiftLeft_eq]
  unfold sideWord
  rw [BitVec.toNat_ofNat, hr]
  have hv : v < 2 ^ 32 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  have e0 : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by omega)
  have e1 : v % 2 ^ 64 * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * v := by rw [e0]; omega
  have e2 : (h + 2 ^ 32 * (v % 2 ^ 32)) % 2 ^ 64 = 2 ^ 32 * v + h := by
    rw [Nat.mod_eq_of_lt hv]; omega
  rw [e1, e2, Nat.two_pow_add_eq_or_of_lt hh, Nat.or_comm]

end SP

end ConLecheX86.F2.Prove.Kept
