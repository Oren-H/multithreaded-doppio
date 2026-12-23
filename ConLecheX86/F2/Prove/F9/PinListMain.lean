import ConLecheX86.F2.Prove.F9.PinListOk
import ConLecheX86.F2.Prove.F9.PinListPass2
import ConLecheX86.F2.Prove.F9.PinListRl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.BlkMember
import ConLecheX86.Prove.F9.PinListOk
import ConLecheX86.Prove.F9.PinListPass2L
import ConLecheX86.Prove.F9.PinListPass2Lr
import ConLecheX86.Prove.F9.PinListPass2Lt
import ConLecheX86.Prove.F9.LpsEq1
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.PinListRl

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Exh (exh)

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

variable [XHost]

theorem lps_nodup_text_eq : ConLecheX86.Text.F2.fn.lps_nodup = ConLecheX86.Text.F9A2.fn.lps_nodup :=
  ConLecheX86.F2.Tie.Checker5_lps_nodup_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_lps_nodup_c3

theorem pin_list_ok_meetsX_rl {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_list_ok k)
    (hN : XInfixAt ConLecheX86.Text.F2.fn.lps_nodup k')
    (hE : (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (hL : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hrl : ∀ x R ra t, RlRuns x R ra t) :
    pinListX.Meets 0 (Kraken.Labels.label! "pin_list_ok") :=
  pin_list_ok_meetsX_of (ConLecheX86.F2.Prove.F9.BlkMember.text_eq ▸ hk) (lps_nodup_text_eq ▸ hN) hE
    (fun x R ra t => pass2_runs (ConLecheX86.F2.Prove.F9.BlkMember.text_eq ▸ hk) hL hE x R ra t) hrl

/-- **`pin_list_ok` meets the X form of `pinListC`**, relative to
`pin_eqe`'s X form and `lps_eq`'s contract, `lps_nodup` by its text. -/
theorem pin_list_ok_meetsX {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_list_ok k)
    (hN : XInfixAt ConLecheX86.Text.F2.fn.lps_nodup k')
    (hE : (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (hL : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinListX.Meets 0 (Kraken.Labels.label! "pin_list_ok") :=
  pin_list_ok_meetsX_rl hk hN hE hL
    (fun x R ra t => r_rl (X86WP.infix_append_left (code_in_text ▸ ConLecheX86.F2.Prove.F9.BlkMember.text_eq ▸ hk))
      hE x R ra t)

end ConLecheX86.F2.Prove.F9.PinList
