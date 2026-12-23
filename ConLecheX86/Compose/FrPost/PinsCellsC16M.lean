import ConLecheX86.Prove.PinsC16.Compose.FrPost.PinsCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutFactsM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Model.Pins
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf pnBlobC pnDumpC pnEntryC pnIdnameC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' words64_zero words32_zero at'_add)
open ConLecheX86.Compose.OuterPins.C16 (PinsG PinsPure)
open ConLecheX86.Prove.F0.LayoutMap (LMap full full_is)

namespace ConLecheX86.Compose.FrPost.C16M

variable [XHost]

theorem pinTabs_c16 : ConLecheX86.Prove.PinsC16.PinTabs = ConLecheX86.Prove.Pins.PinTabs := rfl

end ConLecheX86.Compose.FrPost.C16M
