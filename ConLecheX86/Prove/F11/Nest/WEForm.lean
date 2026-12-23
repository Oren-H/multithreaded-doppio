import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.EnvKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.Nest

variable (T : TierI) [XHost]

/-- **`ibWC` with a fact on the new image**: the pre of `ibWC` (the caller's record `wpre`), the args of `ibWC`
(`wargs`), and the post of `ibEC` (the fact `xpost a v s x'` about the return state and the new image). -/
def ibWEC {α β : Type} (sig : ISig α β) (wpre : α → SepProp) (m : α → EnvV → RM β)
    (xpost : IArgs T α → β → MachineData → KImg T.V → Prop)
    (wargs : IArgs T α → Prop := fun _ => True) : Contract (IArgs T α) :=
  { ibEC T sig m wargs xpost with
    pre := fun a t => KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      (sig.xcells a.a ∗ wpre a.a) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) }

end ConLecheX86.Prove.F11.Nest
