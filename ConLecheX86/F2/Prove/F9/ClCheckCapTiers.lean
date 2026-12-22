import ConLecheX86Text.Version9
import ConLecheX86.Prove.F9.ClCheckCapTiers
import ConLecheX86.F2.Flush.Tiers2

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.F2.Flush.Tiers (Args reads inWords)
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap

structure TierI (I : Iface) where
  /-- The nine words' values: `S_SMALL`, `S_ARENA_TOP`, `S_ARENA_END` and the six others. -/
  tw : BitVec 64 → BitVec 64 → I.P.St → I.G → Args
  /-- The view without the nine words. -/
  VT : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  /-- The view holds the nine words. -/
  v_tier : ∀ S B σ g, I.V S B σ g = ((reads S (tw S B σ g) ∗ cellsAt S (inWords (tw S B σ g))) ∗ VT S B σ g)
  /-- The view's cells give `capTiersC`'s bounds (the store's top is at most its cap, the arena's words at most
  `C_ARENA_WORDS`). -/
  t_args : ∀ S B σ g, I.V S B σ g ⊢
    ⌜(tw S B σ g).small < 2 ^ 64 ∧ (tw S B σ g).P ≤ (tw S B σ g).A ∧
      (tw S B σ g).A ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS⌝ ∗ I.V S B σ g

open ConLecheX86.Prove.F9.ClCheckCap (exG exG_meets frontPure FrontOutT)
open ConLecheX86.F2.Flush.Tiers (outWords capTiersC CapTiersMeets outWords_full)

variable [XHost] (I : Iface) (TI : TierI I) (Bf lof : CallArgs → BitVec 64)

/-- `FrontOut`'s cells at the witness `q` without the nine words. -/
def frontRest (S B lo : BitVec 64) (q : FrontGhost I) (t : MachineData) : SepProp :=
  ((DeclCells S q.d ∗ TI.VT S B q.σ0 q.g0) ∗ OrderCells S q.ob q.os) ∗ StackCells lo t

end ConLecheX86.F2.Prove.F9.ClCheckCap
