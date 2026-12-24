import ConLecheX86.F2.Prove.F7.Moved.MoveText
import ConLecheX86.F2.Compose.Bridge.CtxRead
import ConLecheX86.F2.Compose.Supply.CtxSupply
import ConLecheX86.F2.Compose.Closed.NckC3MPaid.Keep
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86Text.Version37

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Knot.PlugMQ

theorem moveAt_c3 [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    ∃ dm : Nat, dm + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      (ConLecheX86.F2.Prove.F7.Moved.moveC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) dm).Meets 0 (Kraken.Labels.label! "mq_move") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_moved
  exact ⟨32840, by decide, ConLecheX86.F2.Prove.F7.Moved.mq_move_meets hk (ConLecheX86.F2.Compose.Bridge.CtxRead.wholeCtxR M V.WL)
    (nc := 48) (ni := 32) (ConLecheX86.F2.Compose.Supply.CtxSupply.ctxClose_c3N (V := V) (by decide) M V.WL)
    (ConLecheX86.F2.Compose.Closed.NckC3MPaid.keep_inst1K_c3M (ro := ConLecheX86.Text.Version37.rodata) hM V.WL (Nat.le_refl 32))
    (ConLecheX86.F2.Compose.Supply.CtxSupply.ctxFree_c3M M V.WL) (by decide) (by decide) (by decide)⟩

end ConLecheX86.F2.Compose.Knot.PlugMQ
