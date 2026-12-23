import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.IbRoomPos

open Kraken.X64

namespace ConLecheX86.Prove.F11

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

variable (T : TierI)

/-- **The entry fact**: the W_IB room's base is not the null address. -/
def RbPos {α : Type} (a : IArgs T α) : Prop := 0 < a.rb.toNat

def RbSize {α : Type} (a : IArgs T α) : Prop := a.rl.toNat - a.rb.toNat ≤ 2 ^ 30

variable [XHost]

/-- **An `ibC` function that asks a non-null room base** (`ibWC` with no written cells and the entry fact). -/
abbrev ibCP {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β) : Contract (IArgs T α) :=
  ibWC T sig (fun _ => emp) m (RbPos T)

/-- **`ibWC` that also asks a non-null room base.** -/
abbrev ibWCP {α β : Type} (sig : ISig α β) (wpre : α → SepProp) (m : α → EnvV → RM β)
    (wargs : IArgs T α → Prop := fun _ => True) : Contract (IArgs T α) :=
  ibWC T sig wpre m (fun a => wargs a ∧ RbPos T a)

/-- **`ibEC` that also asks a non-null room base.** -/
abbrev ibECP {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β) (xargs : IArgs T α → Prop)
    (xpost : IArgs T α → β → MachineData → KImg T.V → Prop) : Contract (IArgs T α) :=
  ibEC T sig m (fun a => xargs a ∧ RbPos T a) xpost

variable {T}

omit [XHost]

/-- At a call: the callee's ghost has the caller's room base. -/
theorem RbPos.of_rb {α β : Type} {a : IArgs T α} {y : IArgs T β} (h : RbPos T a) (e : y.rb = a.rb) :
    RbPos T y := by
  unfold RbPos at *
  rw [e]
  exact h

theorem RbPos.room {α : Type} {a : IArgs T α} (h : RbPos T a) (hs : RbSize T a) (hr : IbRoomOK a.rb a.rt a.rl) :
    IbRoomOK0 a.rb a.rt a.rl :=
  IbRoomOK0.of_ok hr h hs

/-- At a call: the callee's ghost has the caller's room base and limit. -/
theorem RbSize.of_rbl {α β : Type} {a : IArgs T α} {y : IArgs T β} (h : RbSize T a) (e1 : y.rb = a.rb)
    (e2 : y.rl = a.rl) : RbSize T y := by
  unfold RbSize at *
  rw [e1, e2]
  exact h

theorem RbSize.of_room0 {α : Type} {a : IArgs T α} (h : IbRoomOK0 a.rb a.rt a.rl) : RbSize T a :=
  h.size

theorem RbPos.of_room0 {α : Type} {a : IArgs T α} (h : IbRoomOK0 a.rb a.rt a.rl) : RbPos T a :=
  h.pos

/-- A non-null base gives a non-null top (the address `ib_alloc` returns). -/
theorem RbPos.top_ne {α : Type} {a : IArgs T α} (h : RbPos T a) {top : BitVec 64}
    (hr : IbRoomOK a.rb top a.rl) : top ≠ 0#64 := by
  intro e
  have h1 := hr.le1
  rw [e] at h1
  unfold RbPos at h
  simp at h1
  omega

end ConLecheX86.Prove.F11
