import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.WEForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest

variable (T : TierI) [XHost]

/-- **`ibWC` with a fact on the new image**: the pre of `ibWC` (the caller's record `wpre`), the args of `ibWC`
(`wargs`), and the post of `ibEC` (the fact `xpost a v s x'` about the return state and the new image). -/
def ibWEC {α β : Type} (sig : ISig α β) (wpre : α → SepProp) (m : α → EnvV → RM β)
    (xpost : IArgs T α → β → MachineData → KImg T.V → Prop)
    (wargs : IArgs T α → Prop := fun _ => True) : Contract (IArgs T α) :=
  { ibEC T sig m wargs xpost with
    pre := fun a t => KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      (sig.xcells a.a ∗ wpre a.a) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) }

/-- The outcomes of `ibWEC` are `ibEC`'s (`Outcome` reads the post and the exits, not the pre). -/
theorem ibWEC_outcome {α β : Type} (sig : ISig α β) (wpre : α → SepProp) (m : α → EnvV → RM β)
    (xpost : IArgs T α → β → MachineData → KImg T.V → Prop) (wargs : IArgs T α → Prop)
    (d : Nat) (a : IArgs T α) (F : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) :
    (ibWEC T sig wpre m xpost wargs).Outcome d a F ra t st =
      (ibEC T sig m wargs xpost).Outcome d a F ra t st := rfl

end ConLecheX86.F2.Prove.F11.Nest
