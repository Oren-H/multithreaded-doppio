import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinCrecSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.PinCrec (CK CrecA crecModel)

namespace ConLecheX86.F2.Prove.F9.PinCrec

variable [XHost]

/-- The signature: the four argument registers; 32 bytes of stack
(three pushes and `env_find`'s return cell). -/
def sig : ConLecheX86.F2.Prove.F9.PinsB.PSig CrecA where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ x.st.decodeN a.n = some a.N ∧
    t.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * a.b) ∧ (recG gH a.b = some a.ci ∧ a.ci.toConstantVal.type.hasFvar = false) ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 a.k.code ∧
    t.regs.rcx.toBitVec = BitVec.ofNat 64 (a.nP + 2 ^ 32 * a.nF) ∧ a.nP < 2 ^ 32 ∧ a.nF < 2 ^ 32
  need := 32

def pinCrecC : Contract (ConLecheX86.F2.Prove.F9.PinsB.CArgs CrecA) :=
  ConLecheX86.F2.Prove.F9.PinsB.pC sig (fun x a => some (crecModel x.st x.V a))

end ConLecheX86.F2.Prove.F9.PinCrec
