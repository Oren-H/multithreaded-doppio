import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The reads -/

/-- `2(%r15,%r,4)`, 16 bits: the cutoff in the header unit of the handle in `r`. -/
theorem kn_rd_cut {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F)
    (hr : r.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + r * 4#64 + 2#64) .W16 (BitVec.setWidth 16 (us.getD r.toNat 0#32 >>> 16)) :=
  MemRd.of_words32_ix_atU (c := 2) (o := 2) rfl (IxForm.intro B r 4 2) rfl rfl h (by decide) hr

/-- `(%r15,%r,4)`, 8 bits: the tag in the header unit of the handle in `r`. -/
theorem kn_rd_tag {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F)
    (hr : r.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + r * 4#64 + 0#64) .W8 (BitVec.setWidth 8 (us.getD r.toNat 0#32)) := by
  rw [BitVec.add_zero]
  exact MemRd.of_words32_ix0_lowU rfl (Ix0Form.intro B r 4) h (by decide) hr

/-- `8(%r15,%r,4)`, 64 bits: the index of the variable whose handle is in `r`. -/
theorem kn_rd_ix {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F)
    (hr : r.toNat + 2 + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (B + r * 4#64 + 8#64) .W64 (u64At us (r.toNat + 2)) :=
  MemRd.of_words32_ix_u64U (c := 8) rfl (IxForm.intro B r 4 8) rfl rfl h hr

/-- The address `T + 4 r - 4`, `r` the negative of `q`, from the start of the `l` cells of 4 bytes that end at `T`. -/
theorem kn_arg_off {T r : BitVec 64} {l q : Nat} (hT : 4 * l ≤ T.toNat) (hr : r.toNat = (2 ^ 64 - q) % 2 ^ 64) (hq : q < l) :
    (T + r * 4#64 + 18446744073709551612#64 - (T - BitVec.ofNat 64 (4 * l))).toNat = 4 * (l - 1 - q) := by
  have hl := T.isLt
  have h1 : (T + r * 4#64).toNat = T.toNat - 4 * q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      have hr0 : r.toNat = 0 := by rw [hr]
      rw [BitVec.toNat_add, BitVec.toNat_mul, hr0]; simp only [Nat.zero_mul, Nat.zero_mod, Nat.add_zero]; omega
    · have hr1 : r.toNat = 2 ^ 64 - q := by rw [hr]; omega
      have h4 : (r * 4#64).toNat = 2 ^ 64 - 4 * q := by
        rw [BitVec.toNat_mul, hr1]; simp only [BitVec.toNat_ofNat]; omega
      rw [BitVec.toNat_add, h4]; omega
  have h2 : (T + r * 4#64 + 18446744073709551612#64).toNat = T.toNat - 4 * q - 4 := by
    rw [BitVec.toNat_add, h1]; simp only [BitVec.toNat_ofNat]; omega
  have h3 : (T - BitVec.ofNat 64 (4 * l)).toNat = T.toNat - 4 * l := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub, h2, h3]; omega

/-- `-4(%r8,%rcx,4)`, 32 bits, `r8` the end of the argument cells and `rcx` the negative of `q`: the entry `q` places
before the last one. -/
theorem kn_rd_arg {P F : SepProp} {T r : BitVec 64} {vs : List (BitVec 32)} {q : Nat}
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (T - BitVec.ofNat 64 (4 * vs.length)) vs ∗ F)
    (hT : 4 * vs.length ≤ T.toNat) (hr : r.toNat = (2 ^ 64 - q) % 2 ^ 64) (hq : q < vs.length) :
    X86WP.MemRd (Satisfies P) (T + r * 4#64 + 18446744073709551612#64) .W32 (vs.getD (vs.length - 1 - q) 0#32) := by
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in h (kn_arg_off hT hr hq) (by omega) (by omega)
  rwa [show 4 * (vs.length - 1 - q) / 4 = vs.length - 1 - q by omega] at this

/-! ## Their access checks -/

variable [XHost]

/-- A read of `n` bytes at `c(%r15,%r,4)` stays inside the arena. -/
theorem kn_acc {B r : BitVec 64} {l : Nat} (c n : Nat) (h : RdOK B (4 * l))
    (hr : 4 * r.toNat + c + n ≤ 4 * l) : RdOK (B + r * 4#64 + BitVec.ofNat 64 c) n :=
  RdOK.within h (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)

/-- A read of 8 bytes at `c(%r14)` stays inside the state block. -/
theorem kn_acc_state {S : BitVec 64} (c : Nat) (h : WrOK S 4096) (hc : c + 8 ≤ 4096) :
    RdOK (S + BitVec.ofNat 64 c) 8 :=
  RdOK.within_wr h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- The access check of `kn_rd_arg`. -/
theorem kn_acc_arg {T r : BitVec 64} {l q : Nat} (h : RdOK (T - BitVec.ofNat 64 (4 * l)) (4 * l)) (hT : 4 * l ≤ T.toNat)
    (hr : r.toNat = (2 ^ 64 - q) % 2 ^ 64) (hq : q < l) : RdOK (T + r * 4#64 + 18446744073709551612#64) 4 :=
  RdOK.within h (by rw [kn_arg_off hT hr hq]; omega)

end ConLecheX86.F2.Prove.Walk.Lr
