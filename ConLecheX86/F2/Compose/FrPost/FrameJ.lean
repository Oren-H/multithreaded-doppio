import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameM
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.FrPost.FrameJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model.Layout
open_if_ns ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full otherAreasM)
open ConLecheX86.Prove.F0.LayoutJoinM (genCell)
open ConLecheX86.F2.Prove.F0.LayoutJoinM (memoWordsM lgLocal)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)

namespace ConLecheX86.F2.Compose.FrPost.FrameJ
open_if_ns ConLecheX86.Compose.FrPost.FrameJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

def frAreasJ (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (ConLecheX86.F2.Model.Layout.W_OVL, 16 * ConLecheX86.F2.Model.Layout.C_OVL), (ConLecheX86.F2.Model.Layout.W_OVLMAP, 8 * 2 ^ ConLecheX86.F2.Model.Layout.C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES),
   (ConLecheX86.F2.Model.Layout.W_OVLREC, ConLecheX86.F2.Model.Layout.C_OVLREC), (ConLecheX86.F2.Model.Layout.W_PN, ConLecheX86.F2.Model.Layout.C_PN), (276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (M.limb, M.cLimb), (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.walk, ConLecheX86.F2.Model.Layout.C_WALK_KINDS * ConLecheX86.F2.Model.Layout.C_WALK_BYTES), (M.lmemo, 32 * 2 ^ ConLecheX86.F2.Model.Layout.C_LOCAL_MAXLOG),
   (M.lbv, ConLecheX86.F2.Model.Layout.C_LBV_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.ib, M.cIb), (M.xrec, 2 ^ ConLecheX86.F2.Model.Layout.XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.env, M.cEnv)]
def frWordsJ (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  (F2.Prove.F9.ClCheck.ELM.writesNoTopB M W inl L).filter
    (fun p => decide (p.1 ∈ ConLecheX86.Compose.FrPost.FrameJ.frWordOffsJ))

def frZerosJ : List Nat :=
  ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter
    (fun o => decide (o ∈ ConLecheX86.Compose.FrPost.frZeroOffs))

/-! ## The lists, written out -/

/-! ## The frame -/

variable [XHost]

def FrLayoutJ (M : LMap) (W : BitVec 64) (inl L : Nat) : SepProp :=
  cellsAt W (ConLecheX86.F2.Compose.FrPost.FrameJ.frWordsJ M W inl L) ∗ cellsAt W (ConLecheX86.F2.Compose.FrPost.FrameJ.frZerosJ.map (·, 0#64)) ∗
    zeroAreas W (ConLecheX86.F2.Compose.FrPost.FrameJ.frAreasJ M) ∗ genCell W (BitVec.ofNat 32 1) ∗
    ((W + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.S_OVL_GEN + 4#64) ↦₃₂ (0#32 : BitVec 32))

end ConLecheX86.F2.Compose.FrPost.FrameJ
