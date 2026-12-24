import ConLecheX86.F2.Models.Moved
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.F2.Prove.F11.MovedRun
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig)

namespace ConLecheX86.F2.Prove.F7

/-- **The view `W` holds the table of the open context in its kept part**, beside the single words of `hs`. -/
structure KView.CtxR [XHost] (W : KView) (hs : W.Stk) where
  /-- the number of the names given -/
  top : W.Kept → BitVec 64
  /-- the table's words -/
  ws : W.Kept → List (BitVec 32)
  rest : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cells : ∀ S B k, hs.restSw S B k = (rest S B k ∗ ((S + 3672#64) ↦₆₄ top k) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) (ws k))
  top_set : ∀ k p, top (hs.setSw k p) = top k
  ws_set : ∀ k p, ws (hs.setSw k p) = ws k
  /-- the table stands for the names given -/
  tab : ∀ {fe img k σ}, W.keptOK fe img k σ → ConLecheX86.F2.Prove.Ctx.CtxTab σ.store σ.opened σ.lows (top k) (ws k)
  /-- a name's node holds its place -/
  places : ∀ {fe img k σ}, W.keptOK fe img k σ → ConLecheX86.F2.Prove.Ctx.CtxPlaces σ.opened img.us
  /-- the least handle of a nest is not above the names of the nest -/
  low : ∀ {fe img k σ}, W.keptOK fe img k σ → ∀ (p : Nat) (v : Handle) (l : Nat), σ.opened[p]? = some v → v ≠ 0 → σ.lows[p]? = some l → l ≤ v
  acc : ∀ {S B k}, W.keptAcc S B k → RdOK (S + 277872640#64) (4 * (ws k).length)

namespace Moved

/-- The arguments of `mq_move`. -/
structure MA where
  d : Nat
  a : Handle
  b : Handle

def MA.regs (σ : RState) (x : MA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ t.regs.rdx.toBitVec.toNat = x.d ∧ LiveE σ.store x.a ∧ LiveE σ.store x.b

/-- The answer: 0, or the two new sides in one word. -/
def resM : Option (Handle × Handle) → RState → MachineData → Prop
  | none, _, s => s.regs.rax.toBitVec = 0#64
  | some n, σ, s => s.regs.rax.toBitVec = pack n.1 n.2 ∧ LiveE σ.store n.1 ∧ LiveE σ.store n.2

noncomputable def mqRun (x : MA) : RM (Option (Handle × Handle)) := do
  match ← mqMoveH x.d x.a x.b with
  | none => pure none
  | some m => do
    let n ← withSet m.q m.x' (mqSidesHF2 m x.a x.b)
    pure (some n)

/-- **`mq_move`**, `nm` the stack that it may use. -/
noncomputable abbrev moveC [XHost] (V : KView) (nm : Nat) : Contract (KArgs V MA) :=
  rmC V { regs := MA.regs, res := resM, need := nm } (fun x _ _ => mqRun x) ConLecheX86.Prove.F7.fuelTop

end Moved

end ConLecheX86.F2.Prove.F7
