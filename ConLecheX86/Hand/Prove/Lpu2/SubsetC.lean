import ConLecheX86.Hand.Prove.Lpu.SubsetC
import ConLecheX86.Hand.Lp.Used2

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names)
open ConLecheX86.Hand.Prove.Lpu.Sub (DictAt MaskIn)

namespace ConLecheX86.Hand.Prove.Lpu2.Sub

open ConLecheX86.Hand.Lp

/-- **The answer read on a pair.** For a pair whose claim holds with bit 63 of `m2` clear, the two `MaskIn` answers
together are the subset test of the claimed set. -/
theorem maskIn2_iff_subset {D D2 : List Nat} {o : Option (List Nat)} {m1 m2 : BitVec 64} (h : Claim2 D D2 o m1 m2)
    (hb : m2.getMsbD 0 = false) (P : List Nat) :
    ∃ N, o = some N ∧ (MaskIn D P m1 ∧ MaskIn D2 P m2 ↔ ∀ n ∈ N, n ∈ P) := by
  obtain ⟨N, N1, N2, e, ha, hb2, hP, hQ, hN⟩ := h hb
  refine ⟨N, e, ?_⟩
  rw [ConLecheX86.Hand.Prove.Lpu.Sub.maskIn_iff_subset ha hP, ConLecheX86.Hand.Prove.Lpu.Sub.maskIn_iff_subset hb2 hQ]
  constructor
  · rintro ⟨h1, h2⟩ n hn
    rcases (hN n).mp hn with h | h
    · exact h1 n h
    · exact h2 n h
  · intro H
    exact ⟨fun n hn => H n ((hN n).mpr (Or.inl hn)), fun n hn => H n ((hN n).mpr (Or.inr hn))⟩

/-- Every set bit of a mask word that holds the mask of a set over `D` is below `D`'s length. -/
theorem bits_lt_of_mask {D N : List Nat} {m : BitVec 64} (hm : m.toNat = maskOf D N) :
    ∀ j, m.getLsbD j = true → j < D.length := by
  intro j hj
  have hb : (maskOf D N).testBit j = true := by rw [← hm, BitVec.testBit_toNat]; exact hj
  exact ((testBit_maskOf D N j).mp hb).1

/-! ## The contract -/

/-- The ghost values of a call: the region `rb` with the dictionaries `D` (words `dw`) and `D2` (words `dw2` at byte
512), the counted list `pv`, the masks `m1` and `m2`. -/
structure Args where
  rb : BitVec 64
  dw : List (BitVec 32)
  D : List Nat
  dw2 : List (BitVec 32)
  D2 : List Nat
  pv : List (BitVec 32)
  m1 : BitVec 64
  m2 : BitVec 64

/-- The dictionaries' cells: the 64 words of each. -/
def DCells2 (x : Args) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.rb x.dw) ∗ (X86WP.Heap.pointsToWords32 (x.rb + 512#64) x.dw2)

variable [XHost]

/-- The contract of `lpu2_subset` (System V; `rbx` the region, `rdi` the counted list, `rsi`, `rdx` the masks).
The dictionaries' cells are held and given back unchanged; the list is lent read-only. -/
def lpu2SubsetC : Contract Args where
  pre x t := DCells2 x ∗ pointsToWords32RO t.regs.rdi.toBitVec x.pv
  args x t := t.regs.rbx.toBitVec = x.rb ∧ t.regs.rsi.toBitVec = x.m1 ∧ t.regs.rdx.toBitVec = x.m2 ∧
    DictAt x.D x.dw ∧ DictAt x.D2 x.dw2 ∧ PsOK x.pv ∧
    (∀ j, x.m1.getLsbD j = true → j < x.D.length) ∧ (∀ j, x.m2.getLsbD j = true → j < x.D2.length)
  post x t _ := DCells2 x ∗ pointsToWords32RO t.regs.rdi.toBitVec x.pv
  res x t s := (∃ b : Bool, (b = true ↔ MaskIn x.D (names x.pv) x.m1 ∧ MaskIn x.D2 (names x.pv) x.m2) ∧
    s.regs.rax.toBitVec.toNat = b.toNat) ∧ s.regs.rdi = t.regs.rdi
  acc x t := X86WP.RdOK x.rb 256 ∧ X86WP.RdOK (x.rb + 512#64) 256 ∧
    X86WP.RdOK t.regs.rdi.toBitVec (4 * x.pv.length)

end ConLecheX86.Hand.Prove.Lpu2.Sub
