import ConLecheX86.Prove.F1.ApplyLN
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.MakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaNNum

def regs : NameRec → MachineData → Prop
  | .num q kn, t => t.regs.rsi.toBitVec.toNat = q ∧ t.regs.rdx.toBitVec.toNat = kn
  | _, _ => False

variable [XHost]

inductive Cut | entry

end ConLecheX86.Prove.F1.PaNNum
