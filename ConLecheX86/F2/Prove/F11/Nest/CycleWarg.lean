import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI)

/-- **A restricted `ibKWC` is an `ibKWC` whose `wargs` carry the restriction.**  `restrictC` conjoins `P` to the
whole of `args`, `ibWC` conjoins `wargs` to `ibC`'s; the two differ only in how the three are bracketed. -/
theorem ibKWC_warg {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {wargs : IArgs T α → Prop} {P : IArgs T α → Prop} {d : Nat} {e : Int64}
    (h : (restrictC (ibKWC T sig wpre m wargs) P).Meets d e) :
    (ibKWC T sig wpre m (fun a => wargs a ∧ P a)).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨⟨hargs.1, hargs.2.1⟩, hargs.2.2⟩ hacc hstk

end ConLecheX86.F2.Prove.F11.Nest
