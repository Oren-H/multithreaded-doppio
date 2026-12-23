import ConLecheX86.Prove.F11.CrestForms
import ConLecheX86.Prove.F11.CrestCode
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Crest.Canon

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Crest

variable [XHost] (T : TierI)

/-! ## The frame -/

omit [XHost] in
/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 8) h]
  have e : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
/-- The next 8 bytes below `r - k`. -/
theorem splitk {lo r : BitVec 64} {k k' : Nat} (hk : k + 8 = k') (h : lo.toNat + k' ≤ r.toNat) :
    memRegion lo ((r - BitVec.ofNat 64 k).toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 k') 8 ∗ memRegion lo ((r - BitVec.ofNat 64 k').toNat - lo.toNat) := by
  subst hk
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (r - BitVec.ofNat 64 (k + 8)).toNat = r.toNat - (k + 8) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) (r := r - BitVec.ofNat 64 k) (by rw [e1]; omega)]
  have e3 : r - BitVec.ofNat 64 k - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 (k + 8) := by
    apply BitVec.eq_of_toNat_eq; rw [e2]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e3, e1, e2, show r.toNat - k - 8 - lo.toNat = r.toNat - (k + 8) - lo.toNat by omega]

omit [XHost] in
/-- **The stack area at a frame of nine words** (`[r - 72, r)`: eight pushes and the alignment word). -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  rw [split8 (by omega), splitk (k := 8) (k' := 16) rfl (by omega), splitk (k := 16) (k' := 24) rfl (by omega),
    splitk (k := 24) (k' := 32) rfl (by omega), splitk (k := 32) (k' := 40) rfl (by omega),
    splitk (k := 40) (k' := 48) rfl (by omega), splitk (k := 48) (k' := 56) rfl (by omega),
    splitk (k := 56) (k' := 64) rfl (by omega), splitk (k := 64) (k' := 72) rfl (by omega)]

omit [XHost] in
/-- **The buffer below the frame**: the area `[lo, f)` is the buffer's `n` u32 cells (contents any) at `f - B`, the
rest of the buffer, and the area `[lo, f - B)` left to the callees. -/
theorem area_buf {lo f : BitVec 64} {n B : Nat} (h4 : 4 * n ≤ B) (hB : lo.toNat + B ≤ f.toNat) :
    memRegion lo (f.toNat - lo.toNat) =
      (∃∗ bw : {l : List (BitVec 32) // l.length = n}, X86WP.Heap.pointsToWords32 (f - BitVec.ofNat 64 B) bw.1) ∗
        (memRegion (f - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * n)) (B - 4 * n) ∗
          memRegion lo ((f - BitVec.ofNat 64 B).toNat - lo.toNat)) := by
  have hf := f.isLt
  rw [memRegion_split_below (n := B) hB]
  have e : f.toNat - B - lo.toNat = (f - BitVec.ofNat 64 B).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := B) (by omega)]
    omega
  rw [e, show B = 4 * n + (B - 4 * n) by omega, memRegion_split _ (4 * n) (B - 4 * n) (by omega),
    memRegion_words32B n _ (by omega), show 4 * n + (B - 4 * n) - 4 * n = B - 4 * n by omega,
    show 4 * n + (B - 4 * n) = B by omega, sepConj_assoc]

omit [XHost] in
theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `jxaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "jxaf" : tactic =>
  `(tactic| (repeat (first | exact ConLecheX86.Prove.F11.Crest.Canon.af_base _ |
    refine ConLecheX86.Prove.F11.Crest.Canon.af_cons ?_)))

omit [XHost] in
/-- The text's buffer size (`leaq 15(,%rbp,4), %rcx; andq $-16, %rcx`) is `bufSz n`. -/
theorem bufSz_bv {k : Nat} (hk : 4 * k + 15 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 15#64) &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (r * 4#64 + 15#64).toNat = 4 * k + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hr]
    simp only [BitVec.toNat_ofNat]
    omega
  have h2 : (18446744073709551600#64).toNat = 2 ^ 64 - 16 := by decide
  rw [h1, h2, land_mask16 (by omega), BitVec.toNat_ofNat]
  unfold bufSz; omega

/-! ## The cuts -/

end ConLecheX86.Prove.F11.Crest.Canon
