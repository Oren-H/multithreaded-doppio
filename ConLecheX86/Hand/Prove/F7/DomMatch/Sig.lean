import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.Hand.Models.DomMatch
import ConLecheX86.F2.Models.Strict

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- The arguments of `dom_match`: the domain `e`, the range (`top` and its cells), the candidate `t`. -/
structure DMA where
  e : Handle
  top : BitVec 64
  cs : List (BitVec 32)
  t : Handle

/-- The range's handles (memory order). -/
def DMA.args (x : DMA) : Array Handle := (x.cs.map BitVec.toNat).toArray

/-- The caller's cells: the range, read only. -/
def DMA.xcells (x : DMA) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs

/-- Their access fact. -/
def DMA.xacc [XHost] (x : DMA) : Prop :=
  RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length)

/-- **The one-sided result**: `rax` is `0` or `1`, and `1` means the model's answer is `true`; `0` claims nothing. -/
def resHit (v : Bool) (_ : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat ≤ 1 ∧ (s.regs.rax.toBitVec.toNat = 1 → v = true)

section Form

variable [XHost] (V : KView)

end Form

end ConLecheX86.F2.Prove.F7
