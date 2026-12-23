import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.Compose.FrPost.FrontGrows
import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.Compose.FrPost.HalfMT
import ConLecheX86.Prove.F9.FrPreLCells
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.Values.PartFrSideM
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

namespace ConLecheX86.F2.Compose.FrPost.HPostD

open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)

variable [XHost]

theorem frCall_prems {code ro : Program} {k0 k1 : Nat} (a : CallArgs)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a) :
    (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64 ∧ (Wof a).toNat % 8 = 0 ∧
      a.pb.size < 2 ^ 64 ∧ a.pb.size < 2 ^ 64 :=
  ⟨ConLecheX86.F2.Compose.ValuesM.wEnd_of_call hc.2.1 hc.1 hc.2.2.2.2.1,
    ConLecheX86.Prove.F9.FrPreLCells.wal_of_call a hc.2.2.2.2.1 hc.2.1,
    hc.2.2.2.1,
    hc.2.2.2.2.2.2.1⟩

end ConLecheX86.F2.Compose.FrPost.HPostD
