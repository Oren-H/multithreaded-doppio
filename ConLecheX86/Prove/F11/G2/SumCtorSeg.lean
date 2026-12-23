import ConLecheX86.Prove.F11.G2.SumCtorCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf

section Seg

variable [XHost] (T : TierI)

/-- The free 8-byte local at `off(%rsp)`. -/
abbrev free8 (s : MachineData) (off : BitVec 64) : SepProp := memRegion (s.regs.rsp.toBitVec + off) 8

/-! ### Point 1: before instruction 38 (the first telescope opened and saved) -/

/-! ### Point 2: before instruction 59 (the domains compared, the field telescope opened and saved) -/

/-! ### Point 3: before instruction 73 (the head and the argument count checked: `rax` = nP + nIdx) -/

end Seg

end ConLecheX86.Prove.F11.G2.SumCtor
