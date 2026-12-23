import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.FrMainPinJ5
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.FrontGrows
import ConLecheX86.Compose.FrPost.FrMainBlockJ5M

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.FrPost.PostJ (FrCallJ postFactsJ FrontPureJ)

namespace ConLecheX86.Compose.FrPost.HqMM

variable [XHost]

/-! ## The ghosts' entry facts -/

omit [XHost] in
/-- bi_init's step words at the capped ghost are the pinned table (`FrPreGhost.biG_mws`'s script). -/
theorem biJ_mws_list : (ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)).map BitVec.toNat =
    ConLecheX86.Model.Builtin.biSteps := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id ConLecheX86.Model.Builtin.biSteps]
  refine List.map_congr_left ?_
  intro w hw
  simp only [Function.comp_apply, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (ConLecheX86.Compose.Bridge.FrPreGhost.biSteps_lt w hw)

/-! ## The front ghost at `MM` -/

/-! ## `hq` at `MM` -/

end ConLecheX86.Compose.FrPost.HqMM
