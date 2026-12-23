import X86WP.Mech.Contract
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Hand.Lp.Used

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names)

namespace ConLecheX86.Hand.Prove.Lpu.Sub

open ConLecheX86.Hand.Lp (DictOK)

/-! ## The dictionary and the subset relation -/

/-- The dictionary facts `lpu_subset` reads: at most 63 pairwise different entries, held in the words `dw`. -/
def DictAt (D : List Nat) (dw : List (BitVec 32)) : Prop :=
  D.length ≤ 63 ∧ D.Nodup ∧ DictOK D dw

/-- Every set bit `j` of `m` names a dictionary entry `D[j]` that is in `P`. -/
def MaskIn (D P : List Nat) (m : BitVec 64) : Prop :=
  ∀ j, m.getLsbD j = true → ∃ hj : j < D.length, D[j] ∈ P

/-- **The answer read on masks.** For a mask word that holds the mask of a set `N` of dictionary names, the answer
`MaskIn D P m` is the subset test: every name of `N` is in `P`. -/
theorem maskIn_iff_subset {D N P : List Nat} {m : BitVec 64} (hm : m.toNat = ConLecheX86.Hand.Lp.maskOf D N)
    (hND : ∀ n ∈ N, n ∈ D) : MaskIn D P m ↔ ∀ n ∈ N, n ∈ P := by
  rw [← ConLecheX86.Hand.Lp.subset_of_mask hND]
  constructor
  · intro H j _ hb
    rw [← hm, BitVec.testBit_toNat] at hb
    obtain ⟨_, h⟩ := H j hb
    exact h
  · intro H j hb
    have hb' : (ConLecheX86.Hand.Lp.maskOf D N).testBit j = true := by
      rw [← hm, BitVec.testBit_toNat]; exact hb
    obtain ⟨hj, _⟩ := (ConLecheX86.Hand.Lp.testBit_maskOf D N j).mp hb'
    exact ⟨hj, H j hj hb'⟩

/-! ## The contract -/

/-- The ghost values of a call: the dictionary `D` with its 64 words `dw` at `rb` (the count after them), the
counted list `pv`, the mask `m`. -/
structure Args where
  rb : BitVec 64
  dw : List (BitVec 32)
  D : List Nat
  pv : List (BitVec 32)
  m : BitVec 64

/-- The dictionary's cells: the 64 words and the count at byte 256. -/
def DCells (x : Args) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.rb x.dw) ∗ ((x.rb + 256#64) ↦₃₂ BitVec.ofNat 32 x.D.length)

variable [XHost]

/-- The contract of `lpu_subset` (System V; `rbx` the dictionary, `rdi` the counted list, `rsi` the mask).
The dictionary's cells are held and given back unchanged; the list is lent read-only. -/
def lpuSubsetC : Contract Args where
  pre x t := DCells x ∗ pointsToWords32RO t.regs.rdi.toBitVec x.pv
  args x t := t.regs.rbx.toBitVec = x.rb ∧ t.regs.rsi.toBitVec = x.m ∧ DictAt x.D x.dw ∧ PsOK x.pv
  post x t _ := DCells x ∗ pointsToWords32RO t.regs.rdi.toBitVec x.pv
  res x t s := (∃ b : Bool, (b = true ↔ MaskIn x.D (names x.pv) x.m) ∧ s.regs.rax.toBitVec.toNat = b.toNat) ∧
    s.regs.rdi = t.regs.rdi
  acc x t := X86WP.RdOK x.rb 260 ∧ X86WP.RdOK t.regs.rdi.toBitVec (4 * x.pv.length)

end ConLecheX86.Hand.Prove.Lpu.Sub
