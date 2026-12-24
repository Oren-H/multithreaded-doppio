import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.Prove.F5c.ILPXCode2
import ConLecheX86.Hand.Compose.PlacedIlpx
import ConLecheX86.Hand.Prove.F5c.ILPXMeets2
import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Closed.NestKeepInst
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.ILPXNativeC3

/-- **The native meets of `inst_lparams_x` at the host**, at every entry image, relative to the statement of
`ILPXTop2.ilpx2_meets_of`. -/
theorem ilpx_native_c3_of
    (ilpx2_meets_of : ∀ [XHost] {V : ConLecheX86.Prove.Store.Tables2} {k : Nat},
      XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k →
      (ConLecheX86.F2.Prove.F5c.ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.Hand.Lx.ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask") →
      (ConLecheX86.Hand.Lx.ilpXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] :
    ∀ i0 : ConLecheX86.Prove.Store.StoreTImg, (ConLecheX86.Hand.Lx.ilpXC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "inst_lparams_x") := by
  intro i0
  obtain ⟨_, hk⟩ := ConLecheX86.Hand.Compose.PlacedIlpx.ilpx_placed
  have cal := ConLecheX86.F2.Compose.Closed.PartC3.ilp_callees_c3
    ConLecheX86.F2.Compose.Closed.NestKeepInst.part108Callees_closed (ro := ConLecheX86.Text.Version37.rodata) i0
  exact ilpx2_meets_of hk
    (ConLecheX86.F2.Compose.Closed.PartC3.inst_lparams_c3
      ConLecheX86.F2.Compose.Closed.NestKeepInst.part108Callees_closed (ro := ConLecheX86.Text.Version37.rodata) i0)
    (ConLecheX86.Hand.Prove.F5c.ILPX.ilpAsk_meets_code hk cal)

end ConLecheX86.F2.Compose.Supply.ILPXNativeC3
