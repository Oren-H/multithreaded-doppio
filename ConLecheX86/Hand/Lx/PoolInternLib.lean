import ConLecheX86.Hand.Lx.PoolInternCuts
import ConLecheX86.Prove.F5c.ILPGoConst

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx.PoolIntern

/-! ## The memory facts of the probe -/

theorem pm_pool (S lxb : BitVec 64) (W : List (BitVec 64)) (F : SepProp) :
    pm S lxb W F = (poolBase lxb ↦₆₄* W) ∗ (((S + 3632#64) ↦₆₄ lxb) ∗ F) := by
  unfold pm; rw [sepConj_assoc, sepConj_left_comm]

/-- An offset from a base, back. -/
theorem off_eq (B x : BitVec 64) : B + x - B = x := by rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem Kept.rdi {t s : MachineData} (h : Kept t s) : s.regs.rdi = t.regs.rdi := h.1
theorem Kept.rdx {t s : MachineData} (h : Kept t s) : s.regs.rdx = t.regs.rdx := h.2.2.1
theorem Kept.r14 {t s : MachineData} (h : Kept t s) : s.regs.r14 = t.regs.r14 := h.2.2.2.2.2.2.2.2.1

theorem Kept.trans' {t s S : MachineData} (h2 : Kept t s) (h1 : Kept s S) : Kept t S :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem and_mask (y : Nat) : (y &&& 262140) % 4 = 0 ∧ y &&& 262140 < 262144 := by
  constructor
  · rw [← Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.and_assoc]
    have : (262140 &&& (2 ^ 2 - 1)) = 0 := by decide
    rw [this, Nat.and_zero]
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem ult_t {x y : BitVec 64} (h : x.ult y = true) : x.toNat < y.toNat := by
  simpa [BitVec.ult_eq_decide] using h

theorem ult_f {x y : BitVec 64} (h : x.ult y = false) : y.toNat ≤ x.toNat := by
  simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not] at h; omega

variable [XHost]

/-- The base cell `[S + 3632]`. -/
theorem rdBase (S lxb : BitVec 64) (W : List (BitVec 64)) (F : SepProp) :
    MemRd (Satisfies (pm S lxb W F)) (S + 3632#64) .W64 lxb :=
  MemRd.of_pts64 (F := (poolBase lxb ↦₆₄* W) ∗ F) (by unfold pm; rw [sepConj_assoc]; exact entails_refl _)

/-- The u32 cell `m` of the pool. -/
theorem rdPool {S lxb ea : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {m : Nat}
    (hea : (ea - poolBase lxb).toNat = 4 * m) (hm : m / 2 < W.length) :
    MemRd (Satisfies (pm S lxb W F)) ea .W32 (BitVec.ofNat 32 (u32Of W m)) :=
  rdCell (F := ((S + 3632#64) ↦₆₄ lxb) ∗ F) (by rw [pm_pool]; exact entails_refl _) hea hm

/-- The name `ks[i]`, at `rdi + 4i`, from every pool. -/
theorem rdKs {a : PIA} (hks : KsRd a) (S : BitVec 64) (W : List (BitVec 64)) {i : Nat} {w : BitVec 64}
    (hi : i < a.n) (hw : w.toNat = i) :
    MemRd (Satisfies (pm S a.lxb W a.F)) (a.t.regs.rdi.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.ks.getD i 0)) :=
  (hks (((S + 3632#64) ↦₆₄ a.lxb) ∗ (poolBase a.lxb ↦₆₄* W)) i w hi hw).2

/-- **The record found**: its count is `n` and its names are `ks`; the pool unchanged. -/
theorem got_found {pb : BitVec 64} {pws : List (BitVec 64)} {n off : Nat} {ks : List Handle}
    (hpok : PoolOK pb pws) (hrec : RecOK pb pws (bumpOf pws) off) (hn : recN pws off = n)
    (hnm : ∀ i, i < n → u32Of pws (off / 4 + 1 + i) = ks.getD i 0) (hkl : ks.length = n) :
    PoolGot pb pws pws n ks (off / 4 + 1) := by
  have e : 4 * (off / 4 + 1 - 1) = off := by have := hrec.2.1; omega
  refine ⟨⟨rfl, Nat.le_refl _, fun _ _ _ => rfl⟩, hpok, by omega, by rw [e]; exact hrec, by rw [e]; exact hn, ?_⟩
  apply List.ext_getElem
  · simp [namesAt, hkl]
  · intro j h1 h2
    simp only [namesAt, List.getElem_map, List.getElem_range]
    have hj : j < n := by simp [namesAt] at h1; exact h1
    rw [hnm j hj]
    simp [List.getD_eq_getElem?_getD, h2]

end ConLecheX86.Hand.Lx.PoolIntern
