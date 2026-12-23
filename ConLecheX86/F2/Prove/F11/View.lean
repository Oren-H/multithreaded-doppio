import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.View

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## W_IB lists -/

/-! ## The W_IB room -/

/-! ## The walk frame (T14 walks) -/

/-- The ghosts of a call of an F11 walk with a T14 memo: the store and its arena words, the stack limit word, the
generation, the area's address and words, the stack area's lowest byte. -/
structure WalkArgs where
  st : Store
  ws : List (BitVec 32)
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64

/-- At the entry of a walk's recursive function: the area is whole, the walk's kind `k` holds `P`, (WG), the
guard's slack. -/
def WalkOK (P : BitVec 64 → BitVec 32 → Prop) (k : Nat) (x : WalkArgs) : Prop :=
  x.mws.length = aWords ∧ MemoOK P k x.gen x.mws ∧ StampsLe x.gen x.mws ∧ x.lo.toNat + 48 ≤ x.lim.toNat ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64

/-- At its return: the new area `mws'` is whole, kind `k` still holds `P`, (WG), every other kind's live slots
are those of the entry (`LiveFrom`: an enclosing walk of another kind keeps its invariant). -/
def WalkAfter (P : BitVec 64 → BitVec 32 → Prop) (k : Nat) (x : WalkArgs) (mws' : List (BitVec 64)) : Prop :=
  mws'.length = aWords ∧ MemoOK P k x.gen mws' ∧ StampsLe x.gen mws' ∧
    ∀ j, j < 16 → j ≠ k → LiveFrom j x.gen x.mws x.gen mws'

/-- The access facts of a walk: the arena read, the three walk words, the area written, the stack area. -/
def WalkAcc [XHost] (x : WalkArgs) (t : MachineData) : Prop :=
  RdOK t.regs.r15.toBitVec (4 * x.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F11
