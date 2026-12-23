import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F5.Wscoped2C
import ConLecheX86.Compose.Bridge.RefinePost
import ConLecheX86.M3a.ScopeLink
import ConLeche.Verify.Shift

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View

namespace ConLecheX86.Compose.Bridge.WscopedKnot

/-! ## The model -/

/-- **The model of `wscoped(rdi d, rsi e)`** in the knot's monad: the store read `wscopedBW st d e`. -/
def wscopedH (d : Nat) (e : Handle) : RM Bool := Red.readS (fun st => wscopedBW st d e)

theorem wscopedH_run {d : Nat} {e : Handle} {b : Bool} {σ : RState} (h : wscopedBW σ.store d e = some b) :
    wscopedH d e σ = .ok (b, σ) := by
  simp [wscopedH, Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

/-! ## The knot form -/

/-- The arguments of `wscoped(rdi d, rsi e)`: the cursor `d` (any 64-bit value), the handle `e`. -/
structure WsK where
  d : Nat
  e : Handle

/-- Its registers, and `e` decodes in the model state's store (`Read.wscopedC`'s and `wscoped2C`'s need). -/
def WsK.regs (σ : RState) (x : WsK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.d ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ (σ.store.decodeE x.e).isSome

variable [XHost]

/-- The signature: a `Bool` answer, no caller cells, 16 bytes below the entry. -/
def wsSig : KSig WsK Bool := { regs := WsK.regs, res := resB, need := 16 }

/-! ## The bridge -/

end ConLecheX86.Compose.Bridge.WscopedKnot
