import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Supply.KnotC3Iota
import ConLecheX86.F2.Compose.Closed.KnotDB
import ConLecheX86.F2.Compose.Supply.UwlClosedC3
import ConLecheX86.F2.Compose.Supply.CtxSupply
import ConLecheX86.F2.Prove.View.CtxFreeM

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Fsi

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`hc3` relative to `f_si`** only. -/
theorem knotFns_c3_fsi [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (f_si : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
        ∀ [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] {k : Nat} (n : Nat),
        XInfixAt ConLecheX86.Text.Version26.fn.stuck_irrel k →
        ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
          (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (n + 1) →
        (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
          (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0
          (Kraken.Labels.label! "stuck_irrel")) :
    Hc3 :=
  ConLecheX86.F2.Compose.Supply.KnotC3Iota.knotFns_c3_open5 UwlClosedC3.wmRunAt_c3
    (ConLecheX86.F2.Compose.Closed.KnotDB.oA_c3 (fun M V => ConLecheX86.F2.Prove.View.CtxFreeM.ctxFree_wholeM M V.WL)
      (fun M V => CtxSupply.ctxOpen_c3M (V := V) M V.WL) f_si UwlClosedC3.huwl_c3)

end ConLecheX86.F2.Compose.Supply.KnotC3Fsi
