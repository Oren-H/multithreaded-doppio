import ConLecheX86.F2.Prove.F9.PinListPass2L
import ConLecheX86.F2.Prove.F9.PinListPass2Lr
import ConLecheX86.F2.Prove.F9.PinListPass2Lt
import ConLecheX86.Prove.F9.LpsEq1
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2L
import ConLecheX86.Prove.F9.PinListPass2Lr
import ConLecheX86.Prove.F9.PinListPass2Lt
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

variable [XHost]

theorem pass2_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k)
    (hL : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hE : (Exh.exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Pass2Runs x R ra t := by
  intro s hpre hmem
  have h1 : lpsEq1C.Meets 0 (Kraken.Labels.label! "lps_eq") := lpsEq1_meets hL
  exact (cuts2 x R ra t).runs_label
    (fun
      | .links => r_links hk h1 x R ra t
      | .l => r_l hk h1 x R ra t
      | .lr j => r_lr hk hL hE x R ra t j
      | .lt j => r_lt hk hL hE x R ra t j)
    .links rfl hpre hmem

end ConLecheX86.F2.Prove.F9.PinList
