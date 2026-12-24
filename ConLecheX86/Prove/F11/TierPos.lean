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

theorem RbPos.room {α : Type} {a : IArgs T α} (h : RbPos T a) (hs : RbSize T a) (hr : IbRoomOK a.rb a.rt a.rl) :
    IbRoomOK0 a.rb a.rt a.rl :=
  IbRoomOK0.of_ok hr h hs

end ConLecheX86.Prove.F11
