import ConLecheX86Text.Version37
import ConLecheX86.Hand.Compose.CtCalleesXC3
import ConLecheX86.Hand.Compose.ILPXNativeC3

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.Hand.Compose.CtCalleesXC3Dis

theorem ctCalleesX_c3_closed (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (i0 : ConLecheX86.Prove.Store.StoreTImg),
      ConLecheX86.Hand.Lx.CtAtX.CtCalleesX
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) := by
  intro _ _ i0
  exact ConLecheX86.Hand.Compose.CtCalleesXC3.ctCalleesX_c3_ro (ro := ConLecheX86.Text.Version37.rodata) V i0
    (ConLecheX86.F2.Compose.Supply.ILPXNativeC3.ilpx_native_c3 i0)

end ConLecheX86.Hand.Compose.CtCalleesXC3Dis
