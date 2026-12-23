import ConLecheX86.Check.TwoStepVersion14
import ConLecheX86.Hand.Own.TwoStepTop
import ConLecheX86.Hand.Own.PinCarveV4
import ConLecheX86.F2.Roots.TieRodata
import ConLecheX86.Hand.Own.PinTieText
import ConLecheX86.F2.Compose.Supply.TopBPads

open Kraken.X64

namespace ConLecheX86.Check.Final

theorem version14_two_step_own : ConLecheX86.Check.Strong.TwoStepOwnVersion14 :=
  ConLecheX86.Hand.Own.TwoStepTop.twoStep_top_of
    ConLecheX86.F2.Roots.TieRodata.rodata_data_f2
    ConLecheX86.Hand.Own.PinCarve.V4.hsplit
    ConLecheX86.Hand.Own.PinTieText.pinTie
    ConLecheX86.F2.Compose.Supply.TopBPads.twoStepF2_A_closed_own

end ConLecheX86.Check.Final
