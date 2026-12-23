import ConLecheX86.F2.Prove.F9.LpTopC
import ConLecheX86.Hand.Prove.Lpu.Spec
import ConLecheX86.Hand.Lp.Walk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN)
open ConLecheX86.Hand.Lp (usedN LpInvU DictOK)
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)

namespace ConLecheX86.Hand.Prove.Lpu.Top

/-- The region's offset from `r14` (`W_LPUD`; `r14 = W' + W_S`, `W_S = 0`). -/
abbrev rOff : BitVec 64 := 276824064#64

/-- The facts of the region's contents: the dictionary words hold `D`, the table has its words, the invariant. -/
def RInv (st : Store) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) : Prop :=
  DictOK D dw ∧ ws.length = tWords ∧ LpInvU st (usedN st) D ws

/-- The cells of a call: `allLPN`'s and the region's at `S + rOff`. -/
def TCells (x : NArgs) (S B L : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64)) (D : List Handle)
    (dw : List (BitVec 32)) (ws : List (BitVec 64)) (rsp : BitVec 64) : SepProp :=
  NCells x S B L gen aws rsp ∗ RCells (S + rOff) D dw ws

variable [XHost]

/-! ## The return -/

end ConLecheX86.Hand.Prove.Lpu.Top
