import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.Darg
import ConLecheX86.F2.Prove.F7.Infer.DargText
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Lvl.Zww
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Supply.PartFields

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed cNeed_slack)

namespace ConLecheX86.F2.Compose.Closed.InferBodyC3

abbrev C3 : Program := ConLecheX86.Text.Version37.code
abbrev RO : Program := ConLecheX86.Text.Version37.rodata

variable {V : ConLecheX86.F2.Compose.Views}

theorem hpfsl_c3 : ∀ [XHost] [HostOf C3 RO],
    ∃ k : Nat, XInfixAt ConLecheX86.Text.Version37.fn.former_sort_loop k := by
  intro _ _
  exact HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3t_G7a1_former_sort_loop

end ConLecheX86.F2.Compose.Closed.InferBodyC3
