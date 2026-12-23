import ConLecheX86.Compose.Views
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F5.Spine
import AsmRead
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86Text.Lvl1
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.Prove.F7.Infer.LetIO
import ConLecheX86.Prove.F7.Infer.LitEq
import ConLecheX86.Prove.F7.Infer.ConstB
import ConLecheX86.Prove.F7.Infer.ProjView
import ConLecheX86.Prove.F7.Infer.Proj
import ConLecheX86.Prove.F7.Infer.ProjTail
import ConLecheX86.Prove.F7.Infer.ProjMiss
import ConLecheX86.Compose.Bridge.KeptLbv
import ConLecheX86.Prove.Lvl.Zww
import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Compose.Supply

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer
open ConLecheX86.Prove.F7.Infer.GuardSig (guardC2 instListI)

/-- The one stack reservation this file reads every callee's contract at: above every floor of the written text,
far below the slack bound. -/
def cNeed : Nat := 32

theorem cNeed_slack : cNeed + 512 ≤ cStackSlack := by
  simp only [cNeed, cStackSlack]; omega

section
variable {V : Views}

end

end ConLecheX86.Compose.Supply
