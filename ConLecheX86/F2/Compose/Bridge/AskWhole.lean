import ConLecheX86.F2.Compose.Bridge.KeptPutW
import ConLecheX86.F2.Prove.View.Laws.InstancesM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.Kept

variable [XHost]

def memNoAsk (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp :=
  ((S + 3888#64) ↦₃₂ m.fr.len) ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCells S m ∗ ((S + 640#64) ↦₆₄ m.zmask) ∗ ConLecheX86.Hand.Kept.FrLpu.cells S m.fr.lpu ∗
    ConLecheX86.Hand.Kept.FrLx.cells S m.fr.lx ∗ ConLecheX86.Hand.Kept.FrWsc.cells S m.fr.wsc ∗ ConLecheX86.Hand.Kept.FrLlq.cells S m.fr.llq ∗
      ConLecheX86.Hand.Kept.FrPwm.cells S m.fr.pwm ∗
      (ConLecheX86.Hand.Kept.FrXs.cntCells S m.fr.xs ∗ ConLecheX86.Hand.Kept.FrXs.maskCells S m.fr.xs ∗ ConLecheX86.Hand.Kept.FrXs.stkCells S m.fr.xs ∗
        (((S + 3744#64) ↦₃₂ m.fr.xs.w.mqPlace) ∗ ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32))) ∗ ((S + 3760#64) ↦₆₄ m.fr.xs.w.deepOpen) ∗ ((S + 3824#64) ↦₆₄ m.fr.xs.w.mqGate) ∗
          ((S + 3832#64) ↦₆₄ m.fr.xs.w.mqCred) ∗ ((S + 3848#64) ↦₆₄ m.fr.xs.w.headOn) ∗ ((S + 3752#64) ↦₆₄ m.fr.xs.w.sumOff)) ∗
      ConLecheX86.Hand.Kept.FrCtx.cells S m.fr.ctx ∗ ConLecheX86.Hand.Kept.FrAsk.cells S m.fr.ask ∗ ConLecheX86.Hand.Kept.FrLater.cells S m.fr.later

theorem tblNoHome_ask (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    ConLecheX86.F2.Prove.Kept.MemoTable.tblNoHome S m = (((S + 3768#64) ↦₆₄ m.fr.xs.w.deepSeen) ∗ memNoAsk S m) := by
  unfold ConLecheX86.F2.Prove.Kept.MemoTable.tblNoHome ConLecheX86.F2.Prove.Kept.MemoTable.tblNoLen memNoAsk
  unfold ConLecheX86.Hand.Kept.FrXs.cells ConLecheX86.Hand.Kept.FrXs.tabCells ConLecheX86.Hand.Kept.HmW.cells
  ac_rfl

def restAsk (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ ((S + 3840#64) ↦₆₄ k.irK48) ∗ memNoAsk S k.mem

theorem krestWM_ask (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.InstancesM.krestWM M S k = (((S + 3768#64) ↦₆₄ k.mem.fr.xs.w.deepSeen) ∗ restAsk M S k) := by
  unfold ConLecheX86.F2.Prove.View.InstancesM.krestWM restAsk
  rw [tblNoHome_ask]
  ac_rfl

noncomputable def wholeAskEnvM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    AskEnv (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M L) where
  cnt := fun k => ConLecheX86.Model.HmWords.deepSeen (ConLecheX86.F2.Prove.View.KeptW.mem k).fr.xs.w
  rest := fun S _ k => restAsk M S k
  cells := fun S _ k => krestWM_ask M S k
  ok := fun h => (congrArg (·.deepSeen) h.2.mem.2.2.2.2.2.2.1.words).symm

end ConLecheX86.F2.Compose.Bridge.Kept
