import ConLecheX86.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Bridge.L38
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.L38

variable [XHost]

/-- **The strip**: a contract whose access facts give the state block's fit is met wherever its `withSFit` form is. -/
theorem meets_of_withSFit {V : ConLecheX86.F2.Prove.F7.KView} {α : Type}
    {c : Contract (ConLecheX86.F2.Prove.F7.KArgs V α)} {d : Nat} {entry : Int64}
    (hfit : ∀ a t, c.acc a t → a.S.toNat + 468 < 2 ^ 64)
    (h : (ConLecheX86.F2.Compose.Bridge.L38.withSFit c).Meets d entry) : c.Meets d entry := by
  intro a R ra t hcall hargs hacc hstk
  exact h a R ra t hcall ⟨hargs, hfit _ _ hacc⟩ hacc hstk

end ConLecheX86.F2.Compose.Bridge.L38
