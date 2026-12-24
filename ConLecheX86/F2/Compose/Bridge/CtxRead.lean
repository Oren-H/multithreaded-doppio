import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.F2.Compose.Bridge.CtxKept
import ConLecheX86.F2.Prove.F7.Moved.MoveC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk headW memNSw memNT)
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Compose.Bridge.CtxKept (ctxOK_of ctxAcc_of)

namespace ConLecheX86.F2.Compose.Bridge.CtxRead

/-- The kept part without the single words and without the open context's count and table. -/
def restT (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  headW M S k ∗ TblHead.tblHead S k.mem ∗ TblHead.tblLow S k.mem ∗ FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗
    FrPwm.cells S k.mem.fr.pwm ∗ FrXs.stkCells S k.mem.fr.xs ∗ FrAsk.cells S k.mem.fr.ask ∗ FrXs.cntCells S k.mem.fr.xs ∗ FrXs.maskCells S k.mem.fr.xs ∗
    ((S + 3680#64) ↦₃₂ k.mem.fr.ctx.low) ∗ FrCtx.placeCells S k.mem.fr.ctx ∗ ConLecheX86.F2.Prove.Ctx.FvCells S k.mem.fr.ctx.fv ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

variable [XHost]

/-- **The knot's whole view reads the open context.** -/
def wholeCtxR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : (wholeKView M L).CtxR (wholeStk M L) where
  top := fun k : KeptW => k.mem.fr.ctx.top
  ws := fun k : KeptW => k.mem.fr.ctx.ws
  rest := fun S _ (k : KeptW) => restT M S k
  cells := fun S B (k : KeptW) => by
    show headW M S k ∗ memNSw S k.mem = _
    unfold memNSw memNT restT FrCtx.cells FrCtx.tabCells
    ac_rfl
  top_set := fun _ _ => rfl
  ws_set := fun _ _ => rfl
  tab := fun {_ _ _ _} h => (ctxOK_of h).2.1
  places := fun {_ _ _ _} h => fun p v hp h0 => (h.1.krel.t12.pl p v hp h0).2
  low := fun {_ _ _ _} h p v l hp h0 hl => by
    have hT := (ctxOK_of h).2.1
    have h1 := hT.low p v hp h0
    rw [hl] at h1
    rw [Option.some.inj h1]
    exact hT.lowLe p v hp h0
  acc := fun {_ _ _} h => RdOK.of_wr (ctxAcc_of h).1

end ConLecheX86.F2.Compose.Bridge.CtxRead
