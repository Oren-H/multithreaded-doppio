import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameM
import ConLecheX86.Prove.F9.ClPartsELJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb)
open ConLecheX86.Prove.F0.LayoutMap (LMap full otherAreasM)
open ConLecheX86.Prove.F0.LayoutJoinM (memoWordsM genCell lgLocal)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)

namespace ConLecheX86.Compose.FrPost.FrameJ

/-- The memo words the frame takes: T15's mask, shift and base (`LCells`) and LBV's base (`LbvImg.cells`), all
four of `memoWordsM`. -/
def memoFrOffs : List Nat := [S_LOCAL_MASK, S_LOCAL_SHIFT, S_LOCAL_BASE, S_LBV_BASE]

def frWordOffsJ : List Nat := FrPost.frWordOffs ++ [S_XREC_LIMIT] ++ memoFrOffs

/-- **The frame's fifteen areas** over the map, in `otherAreasM`'s order: `FrameM.frAreasM`'s thirteen with T15
(`32 * 2 ^ C_LOCAL_MAXLOG` bytes at `M.lmemo`) and LBV (`C_LBV_BYTES` at `M.lbv`) after WALK. -/
def frAreasJ (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (M.limb, M.cLimb), (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.ib, M.cIb), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.env, M.cEnv)]

def frWordsJ (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  (ConLecheX86.Prove.F9.ClCheck.ELM.writesNoTopB M W inl L ++ memoWordsM M W inl).filter
    (fun p => decide (p.1 ∈ frWordOffsJ))

def frZerosJ : List Nat :=
  ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (fun o => decide (o ∈ FrPost.frZeroOffs))

/-! ## The lists, written out -/

/-! ## The frame -/

variable [XHost]

def FrLayoutJ (M : LMap) (W : BitVec 64) (inl L : Nat) : SepProp :=
  cellsAt W (frWordsJ M W inl L) ∗ cellsAt W (frZerosJ.map (·, 0#64)) ∗ zeroAreas W (frAreasJ M) ∗
    genCell W (BitVec.ofNat 32 1) ∗ ((W + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ (0#32 : BitVec 32))

def FrFJ (a : CallArgs) : SepProp :=
  FrLayoutJ (ConLecheX86.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) a.b.size (Lof a) ∗ FrPost.FrRO a ∗ anyHeap

end ConLecheX86.Compose.FrPost.FrameJ
