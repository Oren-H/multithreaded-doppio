import ConLecheX86.Prove.F1.PaBVar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaLet

def regs : ExprRec → MachineData → Prop
  | .letE _ ty vl bd _, t => t.regs.rdx.toBitVec.toNat = ty ∧ t.regs.rcx.toBitVec.toNat = vl ∧
      t.regs.r8.toBitVec.toNat = bd
  | _, _ => False

variable [XHost]

end ConLecheX86.Prove.F1.PaLet
