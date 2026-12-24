import ConLecheX86.Prove.F0.LayoutCapM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM
open ConLecheX86.Prove.F0.LayoutCapM

namespace ConLecheX86.Prove.F0.LayoutJoinM

/-! ## 1. The memo line's words -/

/-- The generation cell `S_OVL_GEN`, a u32 at `S + 528`. -/
def genCell (S : BitVec 64) (v : BitVec 32) : SepProp := (S + BitVec.ofNat 64 S_OVL_GEN) ↦₃₂ v

/-! ## 2. The contract -/

/-! ## 3. The obligation and the closing -/

/-! ## 4. Proved facts about the words -/

end ConLecheX86.Prove.F0.LayoutJoinM
