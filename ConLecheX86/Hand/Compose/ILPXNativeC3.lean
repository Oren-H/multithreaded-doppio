import ConLecheX86Text.Version29
import ConLecheX86.Hand.Compose.ILPXNativeC3Of
import ConLecheX86.Hand.Prove.F5c.ILPXTop2

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.ILPXNativeC3

/-- **The native meets of `inst_lparams_x` at the host**, at every entry image `dwT (wTg i0)`. -/
theorem ilpx_native_c3 [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ∀ i0 : ConLecheX86.Prove.Store.StoreTImg, (ConLecheX86.Hand.Lx.ilpXC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "inst_lparams_x") :=
  ilpx_native_c3_of
    (fun [_inst : XHost] {_V} {_k} hk hilp hask => ConLecheX86.Hand.Prove.F5c.ILPXTop2.ilpx2_meets_of hk hilp hask)

end ConLecheX86.F2.Compose.Supply.ILPXNativeC3
