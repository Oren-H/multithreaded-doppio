import ConLecheX86.Compose.FrPost.FrMainBlockJ5M
import ConLecheX86.Compose.Values.PartsTM
import ConLecheX86.Compose.Bridge.InstListW
import ConLecheX86.Prove.F9.ClCheckCapSmall
import ConLecheX86.Prove.F10.BiInit.Acc246

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F10.FrMainC16 (frMainC)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.Compose.ValueM (MapAt mapAtOf MM)
open ConLecheX86.Compose.Value (prelude3)

namespace ConLecheX86.Compose.FrPost.FrSideTJ5MImc

variable [XHost]

abbrev TIimc (a : CallArgs) : SepProp :=
  ConLecheX86.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.Prove.F9.ClCheck.ELM.B a)

end ConLecheX86.Compose.FrPost.FrSideTJ5MImc
