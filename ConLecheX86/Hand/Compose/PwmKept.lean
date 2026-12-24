import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Hand.Kept.FrPwm

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.F2.Prove.Kept.PwmPut (PwmCells)

namespace ConLecheX86.Hand.Compose.PwmKept

open ConLecheX86.F2.Prove.View (KeptW irTailW)

/-! ## 1. The kept cells are PWM's cells and the rest -/

/-- The last atom of the kept cells but PWM's: `S_IR_K48`, the memo code's cells, the zero side's mask word and the
other five tenants. -/
def irTailP (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ tblCells S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗
    FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗
    FrXs.cells S k.mem.fr.xs ∗ FrCtx.cells S k.mem.fr.ctx ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

/-- **The last atom of the kept cells is PWM's cells and the rest.** -/
theorem irTailW_split (S : BitVec 64) (k : KeptW) :
    irTailW S k = (irTailP S k ∗ PwmCells S k.mem.fr.pwm) := by
  simp only [irTailW, tblAll, tblRest, frCells, irTailP, FrPwm.cells]
  ac_rfl

section
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

/-- The kept tables' cells but PWM's, over the map: `keptCellsW` with `irTailP` for its last atom. -/
abbrev keptRestP (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailP S k

/-- **The kept cells over the map are PWM's cells and the rest.** -/
theorem keptCellsW_split (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (PwmCells S k.mem.fr.pwm ∗ keptRestP M S k) := by
  simp only [ConLecheX86.F2.Prove.View.WholeM.keptCellsW, keptRestP, irTailW_split]
  ac_rfl

end

/-! ## 2. The kept image with a new PWM image -/

/-- The kept tables with PWM's image `t` in place of theirs. -/
def withPwm (k : KeptW) (t : FrPwm.Img) : KeptW :=
  { k with mem := { k.mem with fr := { k.mem.fr with pwm := t } } }

theorem keptRestP_withPwm (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW)
    (t : FrPwm.Img) : keptRestP M S (withPwm k t) = keptRestP M S k := rfl

theorem pwm_withPwm (k : KeptW) (t : FrPwm.Img) : (withPwm k t).mem.fr.pwm = t := rfl

/-- **The kept clause over the map with a new PWM image**: PWM's clause is the only part of `keptOKW` that reads
PWM's image. -/
theorem keptOK_withPwm {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) {t : FrPwm.Img} (ht : FrPwm.OK fe σ t) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (withPwm k t) σ :=
  ⟨{ h.1 with }, { h.2 with mem := ⟨h.2.mem.1, h.2.mem.2.1, h.2.mem.2.2.1, h.2.mem.2.2.2.1, h.2.mem.2.2.2.2.1, ht,
    h.2.mem.2.2.2.2.2.2⟩ }⟩

/-- **The kept memo field with a new PWM image is in its place** when PWM's is. -/
theorem memSame_withPwm {k : KeptW} {t : FrPwm.Img} (hs : FrPwm.Same k.mem.fr.pwm t) :
    MemSame k.mem (withPwm k t).mem :=
  ⟨TblSame.refl k.mem, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _, FrLlq.Same.refl _, hs,
    FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩

/-- PWM's clause out of the kept clause over the map. -/
theorem ok_pwm {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : FrPwm.OK fe σ k.mem.fr.pwm :=
  h.2.mem.2.2.2.2.2.1

variable [XHost]

/-- PWM's access facts out of the kept tables' over the map. -/
theorem acc_pwm {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {k : KeptW}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : FrPwm.Acc S k.mem.fr.pwm :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end ConLecheX86.Hand.Compose.PwmKept
