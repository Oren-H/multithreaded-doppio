import ConLecheX86.Prove.F1.PsLinesCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

/-- The callee's stack at a call from a loop cut (`rsp` = `r`, the entry's `rsp` `r + 56`). -/
theorem stk_call {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 56#64) (hstk : StackAt (dc + 64) tr)
    (hdc : dc + 72 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 56#64 - BitVec.ofNat 64 (dc + 64) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in
/-- The parts in front of the frame `R` are dropped into `anyHeap`. -/
theorem drop7 {A1 A2 A3 A4 A5 A6 A7 R : SepProp} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ R) : m ⊨ anyHeap ∗ R :=
  any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm))))))

end ConLecheX86.Prove.F1.PsLines
