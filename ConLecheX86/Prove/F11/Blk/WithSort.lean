import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KArm
import AsmRead
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Rules.AddrArith
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk

open ConLecheX86.Prove.F11

namespace WithSort

/-! ## The text -/

def b0 : Program := ⸨prog|
ib_with_sort:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl %esi, %ebp
  movl $72, %edi
  callq ib_alloc
  movq %rax, %r12
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
ib_with_sort__copy:
  movq (%rbx,%rcx,8), %rax
  movq %rax, (%r12,%rcx,8)
  addq $1, %rcx
  cmpq $9, %rcx
  jb ib_with_sort__copy
  callq st_mk_lzero
  movl %eax, %esi
  movl %ebp, %edi
  callq lvl_equiv
  movl $2, %ecx
  movl %ecx, %edx
  notl %ecx
  andl 24(%r12), %ecx
  orl %ecx, %edx
  cmpl $1, %eax
  cmovnel %ecx, %edx
  movl %edx, 24(%r12)
  movl %ebp, 20(%r12)
  movq %r12, %rax
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1

/-! ## The callees -/

theorem ws_roacc_mem [XHost] {R : RO} (h : ROAcc R) {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact ih h2 hc

theorem ws_inro_rdok [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (ws_roacc_mem hacc hc).sub _ _ (by omega)

/-- `SHB_ISPROP` (bit 1) cleared by the mask `~2`. -/
theorem ws_bit1_clr (w : BitVec 32) : (4294967293#32 &&& w).getLsbD 1 = false := by
  rw [BitVec.getLsbD_and]; simp

/-- `SHB_ISPROP` (bit 1) set by `2 | (~2 & w)`. -/
theorem ws_bit1_set (w : BitVec 32) : (2#32 ||| 4294967293#32 &&& w).getLsbD 1 = true := by
  rw [BitVec.getLsbD_or]; simp

/-- Every other bit kept by the mask `~2`. -/
theorem ws_bit_clr (w : BitVec 32) (i : Nat) (hi : i ≠ 1) : (4294967293#32 &&& w).getLsbD i = w.getLsbD i := by
  rw [BitVec.getLsbD_and]
  by_cases h : i < 32
  · have hb : ∀ j, j < 32 → j ≠ 1 → (4294967293#32 : BitVec 32).getLsbD j = true := by decide
    rw [hb i h hi, Bool.true_and]
  · rw [BitVec.getLsbD_of_ge w i (by omega), Bool.and_false]

/-- Every other bit kept by `2 | (~2 & w)`. -/
theorem ws_bit_set (w : BitVec 32) (i : Nat) (hi : i ≠ 1) :
    (2#32 ||| 4294967293#32 &&& w).getLsbD i = w.getLsbD i := by
  rw [BitVec.getLsbD_or, ws_bit_clr w i hi]
  by_cases h : i < 32
  · have hb : ∀ j, j < 32 → j ≠ 1 → (2#32 : BitVec 32).getLsbD j = false := by decide
    rw [hb i h hi, Bool.false_or]
  · rw [BitVec.getLsbD_of_ge _ i (by omega), Bool.false_or]

/-- The header facts of `withSortIC`'s out for the written header (`SH_RESSORT` := `esi`, bit 1 of `SH_BITS` from
`eax == 1`), as one lemma so that the main proof term stays shallow. -/
theorem ws_hdr_facts (w0 w1 w2 w3 w4 w5 w6 w7 w8 si ax : BitVec 64) (s : Nat) (c : Option Bool)
    (hsi : (BitVec.setWidth 32 si).toNat = s) (hc : (BitVec.setWidth 32 ax).toNat = ob3K c) :
    [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 si),
      putW w3 0 .W32 (if (BitVec.setWidth 32 ax == 1#32) = false then
        4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
      w4, w5, w6, w7, w8].length = 9 ∧
    (∀ j, j ≠ 2 → j ≠ 3 → [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 si),
      putW w3 0 .W32 (if (BitVec.setWidth 32 ax == 1#32) = false then
        4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
      w4, w5, w6, w7, w8].getD j 0#64 = [w0, w1, w2, w3, w4, w5, w6, w7, w8].getD j 0#64) ∧
    lo32 [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 si),
      putW w3 0 .W32 (if (BitVec.setWidth 32 ax == 1#32) = false then
        4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
      w4, w5, w6, w7, w8] 2 = lo32 [w0, w1, w2, w3, w4, w5, w6, w7, w8] 2 ∧
    (hi32 [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 si),
      putW w3 0 .W32 (if (BitVec.setWidth 32 ax == 1#32) = false then
        4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
      w4, w5, w6, w7, w8] 2).toNat = s ∧
    hi32 [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 si),
      putW w3 0 .W32 (if (BitVec.setWidth 32 ax == 1#32) = false then
        4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
      w4, w5, w6, w7, w8] 3 = hi32 [w0, w1, w2, w3, w4, w5, w6, w7, w8] 3 ∧
    (lo32 [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 si),
      putW w3 0 .W32 (if (BitVec.setWidth 32 ax == 1#32) = false then
        4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
      w4, w5, w6, w7, w8] 3).getLsbD 1 = (c == some true) ∧
    (∀ i, i ≠ 1 → (lo32 [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 si),
      putW w3 0 .W32 (if (BitVec.setWidth 32 ax == 1#32) = false then
        4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
      w4, w5, w6, w7, w8] 3).getLsbD i = (lo32 [w0, w1, w2, w3, w4, w5, w6, w7, w8] 3).getLsbD i) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h2 h3
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first
      | exact absurd rfl h2
      | exact absurd rfl h3
      | simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]
  · simp only [lo32, List.getD_cons_succ, List.getD_cons_zero]; exact Walk.lo_putW4 w2 _
  · simp only [hi32, List.getD_cons_succ, List.getD_cons_zero, Walk.hi_putW4]; exact hsi
  · simp only [hi32, List.getD_cons_succ, List.getD_cons_zero]; exact Walk.hi_putW0 w3 _
  · simp only [lo32, List.getD_cons_succ, List.getD_cons_zero, Walk.lo_putW0]
    rcases c with _ | _ | _
    · have heax : BitVec.setWidth 32 ax = 2#32 := BitVec.eq_of_toNat_eq (by rw [hc]; rfl)
      rw [heax, ite_eq_left (by decide)]; exact ws_bit1_clr _
    · have heax : BitVec.setWidth 32 ax = 0#32 := BitVec.eq_of_toNat_eq (by rw [hc]; rfl)
      rw [heax, ite_eq_left (by decide)]; exact ws_bit1_clr _
    · have heax : BitVec.setWidth 32 ax = 1#32 := BitVec.eq_of_toNat_eq (by rw [hc]; rfl)
      rw [heax, ite_eq_right (by decide)]; exact ws_bit1_set _
  · intro i hi
    simp only [lo32, List.getD_cons_succ, List.getD_cons_zero, Walk.lo_putW0]
    split
    · exact ws_bit_clr _ i hi
    · exact ws_bit_set _ i hi

/-- The 9 read-only header cells of a SHAPE (as the stepper leaves them) given back to the chunks. -/
theorem ws_ro_give9 {R : RO} {pa d : BitVec 64} (hd : d = pa)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64} (h : InRO R pa [w0, w1, w2, w3, w4, w5, w6, w7, w8])
    {X : SepProp} :
    ROCells R ∗ ((d ↦₆₄ᵣ w0 ∗ ((d + 8#64) ↦₆₄ᵣ w1 ∗ ((d + 16#64) ↦₆₄ᵣ w2 ∗
      ((d + 24#64) ↦₆₄ᵣ w3 ∗ ((d + 32#64) ↦₆₄ᵣ w4 ∗ ((d + 40#64) ↦₆₄ᵣ w5 ∗ ((d + 48#64) ↦₆₄ᵣ w6 ∗
      ((d + 56#64) ↦₆₄ᵣ w7 ∗ (d + 64#64) ↦₆₄ᵣ w8)))))))) ∗ X) ⊢ ROCells R ∗ X := by
  subst hd
  rw [← sepConj_assoc]
  refine sepConj_mono_left ?_
  have := ro_give h
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at this
  exact this

variable [XHost] (T : TierI)

/-! ## The cut table: the entry only (the copy loop runs 9 times, followed by the stepper) -/

/-! ## The result -/

end WithSort

end ConLecheX86.Prove.F11.Blk
