import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Check.Statement2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre callPost)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F1.Decl (DeclImg)

namespace ConLecheX86.Prove.F9.Top

variable [XHost]

def CallAcc [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) : Prop :=
  RdOK a.inp a.b.size ∧ RdOK a.pins a.pb.size ∧ RdOK a.work a.wlen ∧ WrOK a.work a.wlen ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ WrOK t.regs.rsp.toBitVec 8 ∧
    ∀ x, ConLecheX86.Check.V2.ImageSet code ro k0 k1 x → XHost.rd x

/-- **The top contract**. -/
def clC (code ro : Program) (k0 k1 : Nat) : Contract CallArgs where
  pre a _ := callPre code ro k0 k1 a
  args a t := ConLecheX86.Check.CallIn a t ∧ ConLecheX86.Check.V2.CodeApart code k0 a t
  post _ _ _ := anyHeap
  res a _ s := s.regs.rax.toNat < 4 ∧ ClaimAcc a s.regs.rax.toBitVec
  acc a t := CallAcc code ro k0 k1 a t

def Goal (code ro : Program) (k0 k1 : Nat) : Prop :=
  (clC code ro k0 k1).Meets 0 (Kraken.Labels.label! "cl_check")

/-- The ghost of what the front leaves for the declaration fold. -/
structure FrontGhost (I : Iface) where
  σ0 : I.P.St
  g0 : I.G
  rs : List I.P.Rec
  d : DeclImg
  ob : BitVec 64
  os : List (BitVec 32)

/-- **What `fr_main` must deliver at its return**: the front's model returns `(σ0, rs)` on the input and the pins; DECL / ORDER hold `rs` in
`I`'s view, every record is live, the stack limit fits `lo`; the cells of `σ0` laid out as `g0`, ORDER, and the
stack area `[lo, rsp)` of the call's entry `t` (the same `lo` and `rsp` `drv_fold` is entered with: `cl_check`
calls both at `rsp = S_STACK_TOP`). -/
def FrontOut (I : Iface) (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData) : SepProp :=
  ∃∗ q : FrontGhost I,
    ⌜I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs ∧
      (∀ r ∈ q.rs, I.Live q.σ0 r) ∧ I.LoOK q.g0 lo ∧ AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)⌝ ∗
    ((Cells I S B q.d q.σ0 q.g0 ∗ OrderCells S q.ob q.os) ∗ StackCells lo t)

/-- **The model's side of the top**: the declaration level's view `I` over the concrete parts. What an accept of these
parts says about con-leche is stated where the top theorem uses it. -/
structure TopModel where
  I : Iface

end ConLecheX86.Prove.F9.Top
