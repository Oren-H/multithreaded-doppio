import ConLecheX86.F2.Compose.Supply.LrSupply
import ConLecheX86.F2.Prove.Walk.LrTopMeets

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.LrSupply

variable [XHost]

/-- **`inst_lr` in the knot form.** -/
theorem instLrK_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (P : Places) (w : Walks) :
    (ConLecheX86.F2.Prove.F7.InstLr.instLrK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).Meets 0 (Kraken.Labels.label! "inst_lr") :=
  let ⟨_, hl⟩ := P.lr
  let ⟨_, _, _, _, ht, _, _, _⟩ := ConLecheX86.F2.Prove.Walk.Lr.lr_infix hl
  ConLecheX86.F2.Compose.Bridge.LrKnot.instLrK_of_topCM M L
    (fun st0 vi0 g fe dd => ConLecheX86.F2.Prove.Walk.LrTop.inst_lr_meets ht _ g fe lrDm_ge (top_at P st0 vi0 g fe w ⟨lrDm_ge16, lrDm_lt⟩) (w.clear (calleesM_at P st0 vi0 g fe ⟨lrDm_ge16, lrDm_lt⟩).zero (calleesM_at P st0 vi0 g fe ⟨lrDm_ge16, lrDm_lt⟩).wk)
      (fun p d => walk_at P st0 vi0 g fe w p lrDm_lt lrDm_ge d) dd) lrDm_le

/-- **`inst_lr` in the form `wm_inst_l` calls it.** -/
theorem lrK_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (P : Places) (w : Walks)
    {nd : Nat} (hnd : 232 ≤ nd) :
    (ConLecheX86.F2.Prove.Head.lrK ConLecheX86.Link.Head.LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "inst_lr") :=
  ConLecheX86.F2.Compose.Bridge.LrKnot.lrK_of_instLrK M L hnd (instLrK_whole M L P w)

end ConLecheX86.F2.Compose.Supply.LrSupply
