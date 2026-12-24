import ConLecheX86.Compose.OuterCap
import ConLecheX86.F2.Compose.Bridge.FrPreGhostM
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP
open ConLecheX86.Check (CallArgs bytesOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F1.PgView (lineF)
open ConLecheX86.F2.Prove.F10.Hoist (hoistV)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small)
open ConLecheX86.F2.Model.Layout (C_PBUF C_PBUF_SM)

namespace ConLecheX86.F2.Compose.Bridge.FrPreGhostC16
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **The capped junction ghost**: `FrPreGhostM.xg`'s thirteen fields, with the parser buffers' byte count the
map chose and its u32 bound. -/
def xgC16 (M : LMap) (hpb : M.cPbuf < 2 ^ 32) (T : BiTabs) (vi : CallArgs → T.V.Img) (a : CallArgs) :
    F2.Prove.F10.FrMainC16.Args T lineF hoistV where
  bi := ConLecheX86.F2.Compose.Bridge.FrPreGhostM.biGM M T (vi a) a
  ids := ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 M (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM M a.b.size)
  wi := ConLecheX86.F2.Prove.F9.FrPreLCellsM.wiOf M (Wof a)
    (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0 M (Wof a))
  tb := at' (Wof a) M.tail
  pb := M.cPbuf
  hpb := hpb
  inA := a.inp
  inB := bytesOf a.b
  i0 := 0#64
  o := ConLecheX86.F2.Compose.Values.FrPreM.orderGhost M (Wof a)
  hi := ConLecheX86.Compose.Bridge.FrPreHcellsM.hiW M.toLMap (Wof a)
  pa := 0#64
  pl := 0#64
  c0 := 0#64
  d0 := 0#64
  sm := ConLecheX86.Compose.OuterCap.smallBit (ConLecheX86.Prove.F9.ClCheck.Lof a)

section Fields
variable (M : LMap) (hpb : M.cPbuf < 2 ^ 32) (T : BiTabs) (vi : CallArgs → T.V.Img) (a : CallArgs)

end Fields

end ConLecheX86.F2.Compose.Bridge.FrPreGhostC16
