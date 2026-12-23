import ConLecheX86.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.M3a.Inst1Link
import ConLecheX86.M3a.RedLink
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.L18

/-! ## Handles -/

variable [XHost]

/-! ## The gap form and the form at one reservation -/

/-- **THE GAP as a form**: the knot form `c` with the entry fact that the state block's scratch words do not wrap
past `2^64` (`inst1C`'s `r14 + 468 < 2^64`). -/
def withSFit {V : ConLecheX86.F2.Prove.F7.KView} {α : Type} (c : Contract (ConLecheX86.F2.Prove.F7.KArgs V α)) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs V α) :=
  { c with args := fun a t => c.args a t ∧ a.S.toNat + 468 < 2 ^ 64 }

/-! ## The bridge at one reservation -/

/-! ## The bridge -/

end ConLecheX86.F2.Compose.Bridge.L18
