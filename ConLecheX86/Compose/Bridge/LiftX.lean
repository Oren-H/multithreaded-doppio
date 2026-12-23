import ConLecheX86.Compose.Bridge.MakerLListX
import ConLecheX86.Prove.F11.Iota.PartsAtForms
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F5.InstLiftKDw

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk ConLecheX86.Prove.View
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11 (TierI IbList)
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc)
open ConLecheX86.Compose.Bridge (withArea meets_area FreshFrom freshT storeStep_of_fresh dwT)
open ConLecheX86.Compose.Bridge.MakerLListX (envCells_u32s envAcc_rdOK)
open ConLecheX86.Prove.F5.InstLift (Args instLiftC valsOf rangeAt ilKind VsOK instLiftW_policy_indep)
open ConLecheX86.Prove.F5.InstLiftK (ILView ilTd ilTd_cells' natArgsD frameOf newImg)

namespace ConLecheX86.Compose.Bridge.LiftX

variable [XHost]

/-! ## One contract, two locations: the argument split -/

/-- The contract with one more argument fact. Its memory, outcome and access facts are the contract's own, so a
function meets it as soon as it meets the contract for the arguments that satisfy `p`. -/
def withArgs {α : Type} (c : Contract α) (p : α → Prop) : Contract α :=
  { c with args := fun a t => c.args a t ∧ p a }

/-! ## The owned location: from the proved knot form -/

/-! ## The env case, step one: the window carved out of the KNOT VIEW's environment cells -/

/-! ## The env case: the native at `ilTd`, with the window carved out of the view's env cells -/

section Env

open ConLecheX86.Prove.F5.InstLift
open ConLecheX86.Prove.F5.InstLiftK

end Env

/-! ## The two halves glued: what is left of this bridge is the env case alone -/

end ConLecheX86.Compose.Bridge.LiftX
