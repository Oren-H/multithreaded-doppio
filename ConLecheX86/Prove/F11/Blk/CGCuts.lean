import ConLecheX86.Prove.F11.Blk.CtorGroupsC
import AsmRead
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.Blk.CGModel
import ConLecheX86.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ]

variable [XHost]

inductive Cut | entry | p1 | head | find | st | m | j

/-- The measure's unit of pass 1. -/
abbrev W1 : Nat := 2 ^ 35

end ConLecheX86.Prove.F11.Blk
