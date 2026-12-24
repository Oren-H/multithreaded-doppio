import ConLecheX86.Hand.F2.Prove.Kept.ResWalkX

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.Fresh

/-- **The answer of `res_mark`**: at `true` that of `res_walk` with its R set; at `false` that `res_walk`'s answer is
`false`, and nothing of the R set. -/
def MkRes (x : RArgs) : Bool → HSet → Prop
  | true, vis' => RwRes x true vis'
  | false, _ => ∃ v, RwRes x false v

variable [XHost]

/-- **The contract of `res_mark`**, for entries with `rsp < n`. -/
def resMarkXB (n : Nat) : Contract RArgs :=
  { resWalkXB n with
    post := fun x t s => ∃∗ r : Bool × HSet × List (BitVec 32),
      ⌜MkRes x r.1 r.2.1 ∧ s.regs.rax.toBitVec = (if r.1 then 1#64 else 0#64) ∧
        ArenaOK2 { x.st with res := r.2.1 } r.2.2 ∧ FreshW x.st x.us r.2.2⌝ ∗
      rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x r.2.2 t.regs.rsp.toBitVec }

/-- `res_mark`'s contract at every entry. -/
abbrev resMarkX : Contract RArgs := resMarkXB (2 ^ 64)

end ConLecheX86.F2.Prove.Kept.Fresh
