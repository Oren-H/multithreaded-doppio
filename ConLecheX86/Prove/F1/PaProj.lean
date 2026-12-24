import ConLecheX86.Prove.F1.PaBVar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaProj

def regs : ExprRec → MachineData → Prop
  | .proj tn ix sv, t => t.regs.rsi.toBitVec.toNat = tn ∧ t.regs.rdx.toBitVec.toNat = ix ∧
      t.regs.rcx.toBitVec.toNat = sv
  | _, _ => False

variable [XHost]

end ConLecheX86.Prove.F1.PaProj
