import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86Text.Checker5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM
open ConLecheX86.Prove.F0.LayoutCapM

namespace ConLecheX86.Prove.F0.LayoutJoinM

/-! ## 1. The memo line's words -/

def lgLocal (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_LOCAL_DIVLOG) C_LOCAL_MINLOG C_LOCAL_MAXLOG

/-- The four 64-bit words the memo line adds, in the text's store order (`S_OVL_GEN`, a u32 written between
the shift and the LBV base, is `genCell`). -/
def memoWordsM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_LOCAL_BASE, at' W M.lmemo), (S_LOCAL_MASK, nb ((2 ^ lgLocal inl - 1) * 2 ^ 5)),
   (S_LOCAL_SHIFT, nb (59 - lgLocal inl)), (S_LBV_BASE, at' W M.lbv)]

/-- Their offsets. -/
def memoOffs : List Nat := [S_LOCAL_BASE, S_LOCAL_MASK, S_LOCAL_SHIFT, S_LBV_BASE]

/-- The generation cell `S_OVL_GEN`, a u32 at `S + 528`. -/
def genCell (S : BitVec 64) (v : BitVec 32) : SepProp := (S + BitVec.ofNat 64 S_OVL_GEN) ↦₃₂ v

def writesJoinM (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesCapM M W inl L ++ memoWordsM M W inl

/-- The 64-bit offsets written: the same list in both answers. -/
def offsJoinM : List Nat := (writesJoinM full 0 0 W_END).map Prod.fst

/-! ## 2. The contract -/

def entryLayoutJoinC [XHost] : Contract Args where
  pre x t := readCells t.regs.r14.toBitVec x ∗
    cellsAt t.regs.r14.toBitVec (offsJoinM.map fun o => (o, x.old o)) ∗
    genCell t.regs.r14.toBitVec ((x.old S_OVL_GEN).setWidth 32)
  args x _ := x.inl < 2 ^ 64 ∧ x.L < 2 ^ 64
  post x t _ := readCells t.regs.r14.toBitVec x ∗
    cellsAt t.regs.r14.toBitVec (writesJoinM (ofL x.L) x.W x.inl x.L) ∗
    genCell t.regs.r14.toBitVec (BitVec.ofNat 32 1)
  res x _ _ := W_SMALL_MIN ≤ x.L
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    x.L < W_SMALL_MIN ∧ s.regs.rsp = t.regs.rsp
  acc _ t := WrOK t.regs.r14.toBitVec 4096

/-! ## 3. The obligation and the closing -/

/-! ## 4. Proved facts about the words -/

theorem offsJoinM_eq : offsJoinM = offsCapM ++ memoOffs := by
  simp only [offsJoinM, writesJoinM, List.map_append, offsCapM]
  rfl

end ConLecheX86.Prove.F0.LayoutJoinM
