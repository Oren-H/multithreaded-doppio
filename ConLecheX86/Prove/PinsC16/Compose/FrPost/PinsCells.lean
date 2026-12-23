import ConLecheX86.Compose.FrPost.Cells
import ConLecheX86.Check.Statement2
import ConLecheX86.Prove.PinsC16.Compose.Outer
import ConLecheX86.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86Text.Checker3C16

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Model.Pins
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf pnBlobC pnDumpC pnEntryC pnIdnameC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' words64_zero words32_zero at'_add)
open ConLecheX86.Compose.OuterPins.C16 (PinsG PinsPure)

namespace ConLecheX86.Compose.FrPost.C16

/-- **The capped pins' part at the entry**: `FrPost.pinsEntry` with STRBUF's size `cap` (the word at `S + 2176`). -/
def pinsEntry (W pins : BitVec 64) (sbase : BitVec 64) (sbuf : List (BitVec 8)) (cap : Nat) :
    ConLecheX86.Compose.OuterPins.C16.PinsG where
  p := pins
  W := at' W W_PN
  recs := List.replicate 2048 0
  pb := List.replicate 4194304 0
  g := { scr := ⟨List.replicate 4096 0, List.replicate 131072 0⟩, slot := [0, 0], sbase := sbase, sbuf := sbuf,
         lr := 0, cap := cap }

variable [XHost]

end ConLecheX86.Compose.FrPost.C16
