import ConLecheX86.Prove.F9.PinListPass2Spec
import ConLecheX86.Prove.F9.LpsEqRW

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

variable [XHost]

/-! ## The model's answer -/

/-! ## `lps_eq` on two slices of ONE read-write u32 list (`pin_list_ok__lctor`) -/

structure Args1 where
  p : BitVec 64
  v : List (BitVec 32)
  ia : Nat
  na : Nat
  ib : Nat
  nb : Nat

/-- **`lps_eq` on two slices of one read-write u32 list**: `rdi`/`rsi` the first slice (address, count),
`rdx`/`rcx` the second; `rax = 1` exactly when the two slices are equal; the list comes back unchanged. -/
def lpsEq1C : Contract Args1 where
  pre x _ := X86WP.Heap.pointsToWords32 x.p x.v
  args x t := t.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 (4 * x.ia) ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 x.na ∧
    t.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (4 * x.ib) ∧
    t.regs.rcx.toBitVec = BitVec.ofNat 64 x.nb ∧
    x.ia + x.na ≤ x.v.length ∧ x.ib + x.nb ≤ x.v.length ∧ x.na < 2 ^ 60 ∧ x.nb < 2 ^ 60
  post x _ _ := X86WP.Heap.pointsToWords32 x.p x.v
  res x t s := s.regs.rax.toBitVec =
      (if LpsEqRW.sl x.v x.ia x.na = LpsEqRW.sl x.v x.ib x.nb then 1#64 else 0#64) ∧ LpsEq.Untouched t s
  acc x _ := RdOK (x.p + BitVec.ofNat 64 (4 * x.ia)) (4 * x.na) ∧
    RdOK (x.p + BitVec.ofNat 64 (4 * x.ib)) (4 * x.nb)

/-! ## The existentials of the cuts' memory -/

/-- An existential of a separation assertion, eliminated on a memory. -/
theorem sat_exists {α : Type} {P : α → SepProp} {m : DataMem}
    (h : SepProp.Satisfies (SepProp.sepExists P) m) : ∃ y, SepProp.Satisfies (P y) m := by
  obtain ⟨hp, ⟨y, hy⟩, hk⟩ := h
  exact ⟨y, hp, hy, hk⟩

/-! ## The return -/

end ConLecheX86.Prove.F9.PinList
