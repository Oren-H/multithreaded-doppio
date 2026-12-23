import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.F2.Compose.Knot.CvalNativeDW
import ConLecheX86.F2.Compose.Knot.PlugUD
import ConLecheX86.Hand.Compose.ILPXNativeC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Cval

theorem cvalNativeDW_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ConLecheX86.F2.Compose.Knot.PlugUD.CvalNativeDW := by
  obtain ⟨_, p0⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_const_val_at
  obtain ⟨_, p2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, p3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_get
  obtain ⟨_, p4⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_get
  obtain ⟨_, p5⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_put
  obtain ⟨_, p6⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_put
  obtain ⟨_, p7⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p8⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  exact ConLecheX86.F2.Compose.Knot.CvalNativeDW.cval_native_dw p0 p2 p3 p4 p5 p6 p7 p8
    ConLecheX86.F2.Compose.Supply.ILPXNativeC3.ilpx_native_c3

end ConLecheX86.F2.Compose.Supply.KnotC3Cval
