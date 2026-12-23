import ConLecheX86.Compose.FrPost.FrPostJ5TE
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Prove.F10.FrMainTwinC16
import ConLecheX86.Compose.Supply.PartCarve
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.Prove.F10.PartPrepTwinC16
import ConLecheX86.Prove.F10.PartTwinC
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Compose.FrPost.FrMainBlockJ5MT
import ConLecheX86.Compose.Values.PartsTM
import ConLecheX86.Compose.FrPost.FrSideTJ5MImc

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut FrontOutE TopModel FrontGhost)
open ConLecheX86.Prove.F9.Decl (Cells OrderCells)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F10.FrMainC16 (Args Out frMainC)
open ConLecheX86.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.Prove.F10.PrepTwinC16 (hiKeep16)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ FrontPureJ)
open ConLecheX86.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.Compose.ValueM (MapAt mapAtOf MM mapAtOf_M)
open ConLecheX86.Compose.Value (prelude3)
open ConLecheX86.Compose.FrPost.FrSideTJ5MImc (TIimc)

namespace ConLecheX86.Compose.Supply.PartHpostT

variable [XHost]

omit [XHost] in
/-- The carve's own `anyHeap` folded into the one the post already carries. -/
theorem merge_any (F T : SepProp) : ((F ∗ (T ∗ anyHeap)) ∗ anyHeap) ⊢ (F ∗ T) ∗ anyHeap := by
  refine entails_trans (Entails.of_eq
    (show ((F ∗ (T ∗ anyHeap)) ∗ anyHeap) = ((F ∗ T) ∗ (anyHeap ∗ anyHeap)) by ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

end ConLecheX86.Compose.Supply.PartHpostT
