import ConLecheX86.F2.Again.GiveUpPure
import ConLecheX86.F2.Again.AtEntryText

open Kraken.X64

open X86WP
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

namespace ConLecheX86.F2.Again

/-- **At the front's exit.** -/
theorem atReading_front [XHost] (a : CallArgs) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    AtReadingQ a (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g) :=
  atReading_of_postJ5 a hok g _ _ (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hf)

end ConLecheX86.F2.Again
