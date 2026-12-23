import ConLecheX86.F2.Compose.TopBH
import ConLecheX86.F2.Compose.TopBF
import ConLecheX86.F2.Compose.Values.HpaPluggedB
import ConLecheX86.F2.Compose.Values.HrnClosed
import ConLecheX86.Hand.Own.Top
import ConLecheX86.F2.Prove.F9.FlushIfaceR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

namespace ConLecheX86.F2.Compose.TopB

theorem twoStepF2_HF
    (H : System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs),
      ConLecheX86.F2.Compose.BelowTop.DeclStep.BelowHyps2 ((mapAtOf a).M.lim2 a.b.size))
    (DF : System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs), DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (hstep : ∀ (_ : System.Platform.numBits = 64) (a : CallArgs) [XHost] [HostOf C R],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "decl_step"))
    (hflush : ∀ (h64 : System.Platform.numBits = 64) (a : CallArgs) [XHost] [HostOf C R],
      (ConLecheX86.F2.Prove.F9.FlushR.flushCR (ConLecheX86.F2.Compose.ValueM.IMc a)
        (ConLecheX86.F2.Compose.ValueM.LMc (fun a => DF h64 a) a)).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_H H DF hstep hflush
    (fun h64 => ConLecheX86.F2.Compose.TopBF.fRec2P h64
      ConLecheX86.F2.Compose.Values.HpaPluggedB.hpa_plugged
      ConLecheX86.F2.Compose.Values.HrnPlugged.hrn_plugged)
    (fun h64 => ConLecheX86.F2.Compose.TopBF.hfr2_fRec2P h64
      ConLecheX86.F2.Compose.Values.HpaPluggedB.hpa_plugged
      ConLecheX86.F2.Compose.Values.HrnPlugged.hrn_plugged)

end ConLecheX86.F2.Compose.TopB
