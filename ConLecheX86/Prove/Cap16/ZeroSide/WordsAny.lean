import ConLecheX86.Prove.Cap16.ZeroSide.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Cap16.ZeroSide

variable [XHost]

def zwAnyC : Contract ZwArgs where
  pre x _ := x.p ↦₆₄* x.ws
  args x t := (∃ m : Nat, 1 ≤ m ∧ x.ws.length = 8 * m) ∧ x.p.toNat + x.n ≤ 2 ^ 64 ∧ t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.n
  acc x _ := WrOK x.p x.n
  post := zwC.post
  res := zwC.res

end ConLecheX86.Prove.Cap16.ZeroSide
