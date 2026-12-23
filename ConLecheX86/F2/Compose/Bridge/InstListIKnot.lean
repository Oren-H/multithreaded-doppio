import ConLecheX86.Compose.Bridge.InstListIKnot
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.InstListIKnot

/-! ## Cells and handles -/

/-- The range's cells in memory order, as `rangeC` reads them. -/
def cellsOf (x : ConLecheX86.F2.Prove.F7.Infer.GuardSig.IL) : List (BitVec 32) := x.vs.reverse.map (BitVec.ofNat 32)

theorem cellsOf_length (x : ConLecheX86.F2.Prove.F7.Infer.GuardSig.IL) : (cellsOf x).length = x.vs.length := by
  simp [cellsOf]

/-- Handles below `2^32` read back from their cells. -/
theorem cellsOf_toNat (x : ConLecheX86.F2.Prove.F7.Infer.GuardSig.IL) (h : ∀ v ∈ x.vs, v < 2 ^ 32) :
    (cellsOf x).map BitVec.toNat = x.vs.reverse := by
  unfold cellsOf
  rw [List.map_map]
  have h' : ∀ v ∈ x.vs.reverse, (BitVec.toNat ∘ BitVec.ofNat 32) v = id v := by
    intro v hv
    simp only [Function.comp, BitVec.toNat_ofNat, id]
    exact Nat.mod_eq_of_lt (h v (List.mem_reverse.mp hv))
  rw [List.map_congr_left h', List.map_id]

variable [XHost]

/-! ## The form at one reservation -/

/-! ## The bridge -/

end ConLecheX86.F2.Compose.Bridge.InstListIKnot
