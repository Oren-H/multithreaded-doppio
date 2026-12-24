import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.Supply.PayCallees
import ConLecheX86.F2.Prove.F10.HoistTextC16

open Kraken.X64

open X86WP
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.PayHppK

theorem pay_hpp_closed :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK ConLecheX86.F2.Prove.F10.HoistRoom.hoistV
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16).Meets 712 (Kraken.Labels.label! "pr_prepare") :=
  ConLecheX86.F2.Compose.Supply.PayCallees.pay_hpp
    (fun hk => ConLecheX86.F2.Prove.F10.HoistRoom.hoistV_meets (ConLecheX86.F2.Prove.F10.HoistC16.pr_hoist_meetsK hk))

end ConLecheX86.F2.Compose.Supply.PayHppK
