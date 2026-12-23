import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.M4b.IotaRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PA

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (EnvLink xa LiveL resLs u32s)
open ConLecheX86.Prove.Env (EnvImg)

/-! ## Lists inside the environment's image -/

/-- The u32 cells `hs` at `A` inside the image: `A` is u32 cell `q` of ENV (below its top) or of the overlay's record
area (below its top). -/
def EnvU32At (e : EnvImg) (A : BitVec 64) (hs : List Handle) : Prop :=
  ∃ q, (A = e.eb + BitVec.ofNat 64 (4 * q) ∧ q + hs.length ≤ 2 * e.et ∧
      ∀ i (hi : i < hs.length), ConLecheX86.Prove.Env.u32At e.ews 0 (q + i) = hs[i]) ∨
    (A = e.rb + BitVec.ofNat 64 (4 * q) ∧ q + hs.length ≤ 2 * e.rt ∧
      ∀ i (hi : i < hs.length), ConLecheX86.Prove.Env.u32At e.rws 0 (q + i) = hs[i])

section Callees

variable [XHost] (T : TierI) (L : EnvLink T.V)

/-! ## F11-form callees that keep the image (`ibKW`) -/

/-! ## Knot-form callees with the list's location -/

/-! ## The contract with the liveness -/

abbrev iotaPartsAtLL (nd : Nat) : Contract (IArgs T PA) := iotaPartsAtL T L nd

end Callees

end ConLecheX86.Prove.F11.Iota.PA
