import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.LeaveAt
import ConLecheX86.Hand.Prove.F0.MemoLayout
import ConLecheX86.Hand.Prove.F0.LxLayout
import ConLecheX86.Hand.Prove.F0.BindIdx
import ConLecheX86.Hand.Prove.F0.PwmWords
import ConLecheX86.Hand.Prove.F0.AskWords
import ConLecheX86.Hand.Prove.F0.Pair2Words
import ConLecheX86.Hand.Prove.F0.XlimWord
import ConLecheX86.Hand.Prove.F0.X2Words
import ConLecheX86.Hand.Kept.WnStep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgT2M lgT1M limOf)
open ConLecheX86.Prove.F0.LayoutM (lgAppM)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit)
open ConLecheX86.Hand.Prove.F0.LxLayout (lxWordsM)
open ConLecheX86.Hand.Prove.F0.BindIdx (bindWordsM)
open ConLecheX86.Hand.Prove.F0.PwmWords (pwmWordsM)
open ConLecheX86.Hand.Prove.F0.AskWords (askWordsM)
open ConLecheX86.Hand.Prove.F0.Pair2Words (pair2WordsM)
open ConLecheX86.Hand.Prove.F0.XlimWord (xlWordsM)
open ConLecheX86.Hand.Prove.F0.X2Words (x2WordsM)

namespace ConLecheX86.F2.Prove.F0.LayoutJoinM

/-! ## 1. The memo line's words -/

def lgLocal (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_LOCAL_DIVLOG) C_LOCAL_MINLOG C_LOCAL_MAXLOG

/-- The four 64-bit words of the memo line, in the text's store order (full 452-458). -/
def memoWordsM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_LOCAL_BASE, at' W M.lmemo), (S_LOCAL_MASK, nb ((2 ^ lgLocal inl - 1) * 2 ^ 5)),
   (S_LOCAL_SHIFT, nb (59 - lgLocal inl)), (S_LBV_BASE, at' W M.lbv)]

/-- T_APP's three 64-bit index words at log `lg` (full 220-228, small 729-737). -/
def tappWords (lg : Nat) : List (Nat × BitVec 64) :=
  [(S_TAPP_MASKI, nb (2 ^ lg - 1)), (S_TAPP_SHIFTI, nb (EL_SH_HOT - lg + EL_LG_HOT)), (S_TAPP_CAP, nb (tappLimit lg))]

/-- A side table's four written words (8-byte slots, as XMAP): base, mask, shift, limit. -/
def sideWords (oB oM oS oL : Nat) (base : BitVec 64) (lg : Nat) : List (Nat × BitVec 64) :=
  [(oB, base), (oM, nb ((2 ^ lg - 1) * 2 ^ EL_LG_GEN)), (oS, nb (EL_SH_GEN - lg)), (oL, nb (limOf lg))]

def f2WordsM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  tappWords (lgAppM M.toLMap inl) ++
  sideWords S_T2M_BASE S_T2M_MASK S_T2M_SHIFT S_T2M_LIMIT (at' W M.t2m) (lgT2M M inl) ++
  sideWords S_T1M_BASE S_T1M_MASK S_T1M_SHIFT S_T1M_LIMIT (at' W M.t1m) (lgT1M M inl)

/-! ## 3. The instantiation memo's five words -/

/-- The instantiation memo tables' five words at the INST table's log `lgInstM M inl` (`half = 2 ^ lgInstM M inl
* 8`, one table's bytes): the first table's mask `half - 32` (32-byte slots), the second table's mask `half - 64`
(64-byte slots), the numbers of the two tables' places less 1 (the masks
shifted down by a slot's size), and the second table's base, `half` past the INST area's base `W' + M.inst`. -/
def imWordsM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_IM_MASK, nb (2 ^ lgInstM M inl * 8 - 32)), (S_IM_MASK2, nb (2 ^ lgInstM M inl * 8 - 64)),
   (S_IM_IDX2, nb (2 ^ lgInstM M inl * 8 - 64) >>> 6), (S_IM_IDX, nb (2 ^ lgInstM M inl * 8 - 32) >>> 5),
   (S_IM_BASE2, at' W M.inst + nb (2 ^ lgInstM M inl * 8))]

/-! ## 3b. The arena limit's second word -/

/-- The state word that holds the arena limit less three (the room test of `st_mk_app`'s miss blocks). -/
def S_ARENA_LIMIT_APP : Nat := 88

/-- The arena limit's second word: `S_ARENA_LIMIT_APP := M.arenaLimit - 3`. -/
def appWordsM (M : LMap) : List (Nat × BitVec 64) := [(S_ARENA_LIMIT_APP, nb (M.arenaLimit - 3))]

/-! ## 3c. The numbered walk's step -/

/-- The state word that the numbered walk adds to its key for one binder more. -/
def S_WN_D1 : Nat := 3648

def stepWords : List (Nat × BitVec 64) := [(S_WN_D1, ConLecheX86.Hand.Kept.wnStep)]

/-! ## 4. The whole 64-bit list and the u32 cells -/

/-- The word of T_GEN's first shift: `S_TGEN_FSHIFT := 61 - flgGen`. -/
def fstWordsM (M : LMap) (inl : Nat) : List (Nat × BitVec 64) := [(ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT, nb (61 - ConLecheX86.Hand.Prove.F0.FirstHomes.flgGen M inl))]

def writesBaseB (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesCapM M W inl L ++ memoWordsM M W inl ++ f2WordsM M W inl ++ imWordsM M W inl ++ lxWordsM M W inl ++
    bindWordsM M W inl ++ appWordsM M ++ pwmWordsM M W inl ++ askWordsM M W inl ++ fstWordsM M inl ++ pair2WordsM M W inl ++
    xlWordsM M inl

/-- Their offsets. -/
def offsBaseB : List Nat := (writesBaseB full 0 0 W_END).map Prod.fst

def writesBaseM (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesBaseB M W inl L ++ stepWords

/-- The 64-bit offsets written: the same list in both answers. -/
def offsBaseM : List Nat := (writesBaseM full 0 0 W_END).map Prod.fst

def writesJoinB (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) := writesBaseB M W inl L ++ x2WordsM M W inl

def writesXM (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesJoinB M W inl L ++ stepWords

def offsXM : List Nat := (writesXM full 0 0 W_END).map Prod.fst

def S_WK_MARK : Nat := 96

def markOf (M : LMap) (W : BitVec 64) : BitVec 64 := if M.stackHi = W_STACK_HI then 1#64 else at' W M.stackHi - 16777216#64

def S_PLACE_SPENT : Nat := 3976

def spentOf (M : LMap) : BitVec 64 := if M.stackHi = W_STACK_HI then 0#64 else 9223372036586340352#64

def markWords (M : LMap) (W : BitVec 64) : List (Nat × BitVec 64) := [(S_WK_MARK, markOf M W), (S_PLACE_SPENT, spentOf M)]

def writesJoinM (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesXM M W inl L ++ markWords M W

/-- The 64-bit offsets written: the same list in both answers. -/
def offsJoinM : List Nat := (writesJoinM full 0 0 W_END).map Prod.fst

/-- A u32 cell at `base + o`. -/
def u32At (base : BitVec 64) (o : Nat) (v : BitVec 32) : SepProp := (base + BitVec.ofNat 64 o) ↦₃₂ v

def readCells (S : BitVec 64) (x : ConLecheX86.Prove.F0.Layout.Args) : SepProp :=
  ((S + BitVec.ofNat 64 S_WBASE) ↦₆₄ x.W) ∗ ((S + BitVec.ofNat 64 S_IN_LEN) ↦₆₄ nb x.inl) ∗
    ((S + BitVec.ofNat 64 S_WORK_LEN) ↦₆₄ nb x.L)

structure Args2 extends ConLecheX86.Prove.F0.Layout.Args where
  oldB1 : BitVec 32

/-- The arena cell at the chosen map, on a return only. -/
def b1Cell (x : Args2) (v : BitVec 32) : SepProp :=
  if W_SMALL_MIN ≤ x.L then u32At (at' x.W (ofL x.L).arena) OFF_B1 v else emp

/-! ## 5. The contract -/

def entryLayoutJoinC [XHost] : Contract Args2 where
  pre x t := readCells t.regs.r14.toBitVec x.toArgs ∗
    cellsAt t.regs.r14.toBitVec (offsJoinM.map fun o => (o, x.old o)) ∗
    u32At t.regs.r14.toBitVec S_OVL_GEN ((x.old S_OVL_GEN).setWidth 32) ∗
    u32At t.regs.r14.toBitVec S_HSAT ((x.old S_HSAT).setWidth 32) ∗
    b1Cell x x.oldB1
  args x t := x.inl < 2 ^ 64 ∧ x.L < 2 ^ 64 ∧ x.old S_WN_D1 = 0#64 ∧ x.old ConLecheX86.Hand.Prove.F0.X2Words.S_X2_ON = 0#64 ∧ t.regs.r14.toBitVec = x.W
  post x t _ := readCells t.regs.r14.toBitVec x.toArgs ∗
    cellsAt t.regs.r14.toBitVec (writesJoinM (ofL x.L) x.W x.inl x.L) ∗
    u32At t.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗
    u32At t.regs.r14.toBitVec S_HSAT (BitVec.ofNat 32 HEIGHT_FIELD) ∗
    b1Cell x 0#32
  res x _ _ := W_SMALL_MIN ≤ x.L
  ends x t a s := ConLecheX86.Prove.Exit.LeaveAt t a s ∧ x.L < W_SMALL_MIN
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧
    (W_SMALL_MIN ≤ x.L → WrOK (at' x.W (ofL x.L).arena + BitVec.ofNat 64 OFF_B1) 4)

def entryLayoutXJoinC [XHost] : Contract Args2 where
  pre x t := readCells t.regs.r14.toBitVec x.toArgs ∗
    cellsAt t.regs.r14.toBitVec (offsXM.map fun o => (o, x.old o)) ∗
    u32At t.regs.r14.toBitVec S_OVL_GEN ((x.old S_OVL_GEN).setWidth 32) ∗
    u32At t.regs.r14.toBitVec S_HSAT ((x.old S_HSAT).setWidth 32) ∗
    b1Cell x x.oldB1
  args x t := x.inl < 2 ^ 64 ∧ x.L < 2 ^ 64 ∧ x.old S_WN_D1 = 0#64 ∧ x.old ConLecheX86.Hand.Prove.F0.X2Words.S_X2_ON = 0#64 ∧ t.regs.r14.toBitVec = x.W
  post x t _ := readCells t.regs.r14.toBitVec x.toArgs ∗
    cellsAt t.regs.r14.toBitVec (writesXM (ofL x.L) x.W x.inl x.L) ∗
    u32At t.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗
    u32At t.regs.r14.toBitVec S_HSAT (BitVec.ofNat 32 HEIGHT_FIELD) ∗
    b1Cell x 0#32
  res x _ _ := W_SMALL_MIN ≤ x.L
  ends x t a s := ConLecheX86.Prove.Exit.LeaveAt t a s ∧ x.L < W_SMALL_MIN
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧
    (W_SMALL_MIN ≤ x.L → WrOK (at' x.W (ofL x.L).arena + BitVec.ofNat 64 OFF_B1) 4)

def entryLayoutBaseC [XHost] : Contract Args2 where
  pre x t := readCells t.regs.r14.toBitVec x.toArgs ∗
    cellsAt t.regs.r14.toBitVec (offsBaseM.map fun o => (o, x.old o)) ∗
    u32At t.regs.r14.toBitVec S_OVL_GEN ((x.old S_OVL_GEN).setWidth 32) ∗
    u32At t.regs.r14.toBitVec S_HSAT ((x.old S_HSAT).setWidth 32) ∗
    b1Cell x x.oldB1
  args x _ := x.inl < 2 ^ 64 ∧ x.L < 2 ^ 64 ∧ x.old S_WN_D1 = 0#64
  post x t _ := readCells t.regs.r14.toBitVec x.toArgs ∗
    cellsAt t.regs.r14.toBitVec (writesBaseM (ofL x.L) x.W x.inl x.L) ∗
    u32At t.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗
    u32At t.regs.r14.toBitVec S_HSAT (BitVec.ofNat 32 HEIGHT_FIELD) ∗
    b1Cell x 0#32
  res x _ _ := W_SMALL_MIN ≤ x.L
  ends x t a s := ConLecheX86.Prove.Exit.LeaveAt t a s ∧ x.L < W_SMALL_MIN ∧ s.regs.rsp = t.regs.rsp
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧
    (W_SMALL_MIN ≤ x.L → WrOK (at' x.W (ofL x.L).arena + BitVec.ofNat 64 OFF_B1) 4)

/-! ## 6. The obligation and the closing -/

/-! ## 7. Facts about the words -/

end ConLecheX86.F2.Prove.F0.LayoutJoinM
