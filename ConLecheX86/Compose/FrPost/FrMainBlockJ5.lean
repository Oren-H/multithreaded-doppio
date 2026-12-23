import ConLecheX86.Compose.FrPost.FrMainBlockJ
import ConLecheX86.Compose.Bridge.FrPreJ5

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_STACK_LO C_BIH)
open ConLecheX86.Check (CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (BiTabs RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrameJ (FrFJ)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets XgJ xgJ xgJ_ok)
open ConLecheX86.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.Compose.Bridge.FrPreSplit12J (viOfLM)

namespace ConLecheX86.Compose.FrPost.FrMainBlockJ5

variable [XHost]

/-! ## The ghost at stage 5 -/

/-- **The stage-5 ghost**: `FrMainBlockJ.xgJ` at the front's tables over the call's map, with the view's entry
image `viOfLM`. -/
def xgJ5 (a : CallArgs) : Args (ConLecheX86.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV :=
  xgJ ConLecheX86.Compose.Bridge.FrontTM.frontT (fun a => viOfLM (mapOf a) (Wof a) a.b.size) a

/-- `xgJ5` has every field `FrPreJ5.fr_preJ5` asks for. -/
theorem xgJ5_ok (a : CallArgs) : XgJ (ConLecheX86.Compose.Bridge.FrontTM.frontT (mapOf a)) a (xgJ5 a) :=
  xgJ_ok ConLecheX86.Compose.Bridge.FrontTM.frontT (fun a => viOfLM (mapOf a) (Wof a) a.b.size) a

/-- `xgJ5`'s view image is `viOfLM`. -/
theorem xgJ5_vi (a : CallArgs) : (xgJ5 a).bi.vi = viOfLM (mapOf a) (Wof a) a.b.size := rfl

/-! ## The block -/

end ConLecheX86.Compose.FrPost.FrMainBlockJ5

/-! ## The axioms of what this file adds -/
