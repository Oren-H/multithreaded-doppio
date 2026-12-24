import ConLecheX86.F2.Prove.F7.Moved.MoveMeets
import ConLecheX86.F2.Prove.F7.Moved.CodeText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F7.Moved

theorem mq_move_meets [XHost] {W : KView} {hs : W.Stk} {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.moved k) (hc : W.CtxR hs) {nm nc ni : Nat}
    (hcl : (ctxCloseC (KView.withEnv W) nc).Meets 0 (Kraken.Labels.label! "ctx_close")) (hin : (inst1K (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hfree : CtxFree (KView.withEnv W)) (hnm : 32840 ≤ nm) (hnc : nc + 40 ≤ nm) (hni : ni + 40 ≤ nm) : (moveC (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "mq_move") := by
  rw [moved_text] at hk
  exact move_meets hk.append_left hk.append_right hc hcl hin hfree hnm hnc hni

end ConLecheX86.F2.Prove.F7.Moved
