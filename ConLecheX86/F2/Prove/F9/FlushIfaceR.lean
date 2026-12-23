import ConLecheX86.Prove.F9.FlushIface

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD DeclShape room)
open ConLecheX86.Prove.F9.Flush (BndW FlushI LArgs)

namespace ConLecheX86.F2.Prove.F9.FlushR

/-- **The boundary test is false** when the words of T_APP, T_LAM and T_PI are the room left and the limit less
the mark: the arena top is at most the scratch mark, each of the three tables' mark word at most its room word, and
the generic table's count at most its mark (unsigned, as the text's `ja` and `jb` read them). -/
def BndClearR (w : BndW) : Prop :=
  w.atop.toNat ≤ w.smark.toNat ∧ w.mapp.toNat ≤ w.capp.toNat ∧ w.mlam.toNat ≤ w.clam.toNat ∧
    w.mpi.toNat ≤ w.cpi.toNat ∧ w.cgen.toNat ≤ w.mgen.toNat

variable (I : Iface)

/-- **The flush** (`cap_flush`'s contract) with the boundary test of `BndClearR`: it returns with the model's
flush done (`Fl`), the test false on the new words and the stack floor kept, or it ends in the give-up form. -/
def flushCR [XHost] (F : FlushI I) : Contract (LArgs I) where
  pre x t := Cells I x.S x.B x.d x.s x.g ∗ StackCells x.lo t
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ DeclShape x.d ∧ I.LoOK x.g x.lo ∧
    x.lo.toNat + (room + 32) ≤ t.regs.rsp.toBitVec.toNat ∧ F.Tiled x.s x.g
  post x t _ := ∃∗ p : I.P.St × I.G,
    ⌜F.Fl x.s x.g p.1 p.2 ∧ BndClearR (F.bnd x.S x.B p.1 p.2) ∧ I.LoOK p.2 x.lo ∧ F.Tiled p.1 p.2⌝ ∗
      (Cells I x.S x.B x.d p.1 p.2 ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F9.FlushR
