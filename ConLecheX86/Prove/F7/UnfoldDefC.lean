import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F5c.ConstAtC
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.UnfoldDef

open ConLecheX86.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## `mk_app_n` in the knot form -/

/-- `mk_app_n(rdi f, rsi buf, rdx 0, rcx n)`: the head and the argument handles, `n` u32 cells at `buf`. -/
structure AppNA where
  f : Handle
  buf : BitVec 64
  args : List Handle

def AppNA.regs (σ : RState) (x : AppNA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec = x.buf ∧ t.regs.rdx.toBitVec.toNat = 0 ∧
    t.regs.rcx.toBitVec.toNat = x.args.length ∧ LiveE σ.store x.f ∧ ∀ a ∈ x.args, LiveE σ.store a

/-- The caller's buffer, read only (back unchanged). -/
def AppNA.xcells (x : AppNA) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 x.buf (x.args.map (BitVec.ofNat 32))

def AppNA.xacc [XHost] (x : AppNA) : Prop :=
  RdOK x.buf (4 * x.args.length) ∧ x.buf.toNat + 4 * x.args.length ≤ 2 ^ 64

variable [XHost]

variable (W : KView)

end ConLecheX86.Prove.F7.UnfoldDef
