import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.IbRoomPos
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable (T : TierI)

/-- **The entry fact**: the W_IB room's base is not the null address. -/
def RbPos {α : Type} (a : IArgs T α) : Prop := 0 < a.rb.toNat

def RbSize {α : Type} (a : IArgs T α) : Prop := a.rl.toNat - a.rb.toNat ≤ 2 ^ 30

/-- **Nothing is open**: the store's open context is empty at the call. The block's own variables
have numbers of their own; con-leche's value of a term (M4b's `StateOK`) is asked with nothing open. A callee keeps it
(`Store.Ext.ctx`). -/
def NoneOpen {α : Type} (a : IArgs T α) : Prop := a.σ.store.ctx = []

variable [XHost]

variable {T}

omit [XHost]

/-- At a call: the callee's ghost has the caller's room base. -/
theorem RbPos.of_rb {α β : Type} {a : IArgs T α} {y : IArgs T β} (h : RbPos T a) (e : y.rb = a.rb) :
    RbPos T y := by
  unfold RbPos at *
  rw [e]
  exact h

/-- At a call: the callee's state has grown from the caller's. -/
theorem NoneOpen.of_ext {α β : Type} {a : IArgs T α} {y : IArgs T β} (h : NoneOpen T a) (e : a.σ.store.Ext y.σ.store) :
    NoneOpen T y := e.ctx.trans h

/-- At a call: the callee's ghost has the caller's room base and limit. -/
theorem RbSize.of_rbl {α β : Type} {a : IArgs T α} {y : IArgs T β} (h : RbSize T a) (e1 : y.rb = a.rb)
    (e2 : y.rl = a.rl) : RbSize T y := by
  unfold RbSize at *
  rw [e1, e2]
  exact h

end ConLecheX86.F2.Prove.F11
