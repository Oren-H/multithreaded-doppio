import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.Prove.Kept.XGetL

open Kraken.X64

open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept

def SX (m : SideImg) : XImg :=
  { mbase := m.base, lg := m.lg, count := m.count, limit := m.limit, slots := m.slots, rbase := 0, top := 1,
    recs := [], rlim := 1, ord := m.ord }

/-- The first place's byte offset on a node's path, as the texts compute it: `leaq (,%r,4)`, the mask. -/
theorem side_rax0 (t : SideImg) {r : BitVec 64} {h : Nat} (hord : t.ord = true) (hr : r.toNat = h) (h32 : h < 2 ^ 32) (h4 : 4 ≤ t.lg) (h2 : t.lg ≤ 31) :
    ((r * 4#64) &&& BitVec.ofNat 64 ((t.n - 1) * 8)).toNat = 8 * (SX t).place h 0 :=
  XGet.XB.raxN (SX t) hord hr h32 h4 h2

/-- The word a put stores: the key in the low half, the value's low 32 bits in the high half. -/
def sideWord (h v : Nat) : BitVec 64 := BitVec.ofNat 64 (h + 2 ^ 32 * (v % 2 ^ 32))

/-- **A side table after the put of `h ↦ v`**: the probe stops at the key's slot (overwritten) or at the empty
slot ending its chain; there a new slot is written and the count goes one up only while `count < limit`; else
nothing is written (`jae kr_type_put__t1done`, `jae kr_wcore_put__done`). -/
def sidePut (m : SideImg) (h v : Nat) : SideImg :=
  if m.slot ((SX m).stop h) ≠ 0#64 then { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), bits := setBit m.bits h }
  else if m.count < m.limit then
    { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := m.count + 1, bits := setBit m.bits h }
  else m

namespace SP

/-- An empty slot: a side table is never full (`count = occ ≤ limit < n`). -/
theorem free {m : SideImg} (hok : SideOK m) : ∃ i, i < (SX m).n ∧ (SX m).slot i = 0#64 := by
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

/-- Every path meets an empty slot. -/
theorem exists_empty {m : SideImg} (hok : SideOK m) (h : Nat) : ∃ de, de < (SX m).len ∧ (SX m).slot ((SX m).place h de) = 0#64 :=
  XGet.XL.exists_empty (free hok) h

/-- A put keeps the table's kind. -/
theorem sidePut_short (m : SideImg) (h v : Nat) : (sidePut m h v).ord = m.ord := by
  unfold sidePut; split
  · rfl
  · split <;> rfl

theorem sidePut_full (m : SideImg) {h v : Nat} (hz : m.slot ((SX m).stop h) = 0#64) (hc : ¬ m.count < m.limit) :
    sidePut m h v = m := by
  simp only [sidePut, hz, ne_eq, not_true_eq_false, ↓reduceIte, hc]

theorem sidePut_hit (m : SideImg) {h v : Nat} (hnz : m.slot ((SX m).stop h) ≠ 0#64) :
    sidePut m h v = { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), bits := setBit m.bits h } := by
  simp only [sidePut, ne_eq, hnz, not_false_eq_true, ↓reduceIte]

theorem sidePut_new (m : SideImg) {h v : Nat} (hz : m.slot ((SX m).stop h) = 0#64) (hc : m.count < m.limit) :
    sidePut m h v = { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := m.count + 1, bits := setBit m.bits h } := by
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
