import ConLecheX86.F2.Prove.F9.FlushInstTheMAt
import ConLecheX86.F2.Prove.F9.MemoWords

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store (LitCell BvarCells SideImg SideCells T1MCells T2MCells)
open ConLecheX86.Prove.Kept (XImg XCells PairCells LGCells DCells)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.View.WholeM (keptCellsW)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR topW)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushR (MemoW MemoCells MemoSplit)

namespace ConLecheX86.F2.Prove.F9.FlushInst

/-- The six words of a state's kept tables: limit and count of the reduction results, of `whnfCore`'s results, of the
types. -/
def memoW (k : KeptW) : MemoW where
  rlim := BitVec.ofNat 64 k.x.limit
  rcnt := BitVec.ofNat 64 k.x.count
  wlim := BitVec.ofNat 64 k.t2m.limit
  wcnt := BitVec.ofNat 64 k.t2m.count
  tlim := BitVec.ofNat 64 k.t1m.limit
  tcnt := BitVec.ofNat 64 k.t1m.count

/-- The cells of the reduction results without limit and count. -/
def XRest (S : BitVec 64) (t : XImg) : SepProp :=
  ((S + 552#64) ↦₆₄ BitVec.ofNat 64 t.top) ∗ ((S + 560#64) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
    ((S + 568#64) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ ((S + 880#64) ↦₆₄ t.mbase) ∗ ((S + 888#64) ↦₆₄ t.rbase) ∗
    ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 t.rlim) ∗ (t.mbase ↦₆₄* t.slots) ∗ (t.rbase ↦₆₄* t.recs)

theorem x_split (S : BitVec 64) (t : XImg) :
    XCells S t = (((S + 584#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ ((S + 576#64) ↦₆₄ BitVec.ofNat 64 t.count) ∗
      XRest S t) := by
  simp only [XCells, XRest]
  ac_rfl

/-- A side table's cells without limit and count. -/
def SideRest (S o0 o1 o2 : BitVec 64) (t : SideImg) : SepProp :=
  ((S + o0) ↦₆₄ t.base) ∗ ((S + o1) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
    ((S + o2) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ (t.base ↦₆₄* t.slots)

theorem side_split (S o0 o1 o2 o3 o4 : BitVec 64) (t : SideImg) :
    SideCells S o0 o1 o2 o3 o4 t = (((S + o4) ↦₆₄ BitVec.ofNat 64 t.limit) ∗
      ((S + o3) ↦₆₄ BitVec.ofNat 64 t.count) ∗ SideRest S o0 o1 o2 t) := by
  simp only [SideCells, SideRest]
  ac_rfl

/-- The kept tables' cells without the six words. -/
def KeptRest [XHost] (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XRest S k.x ∗ SideRest S 1496#64 1504#64 1512#64 k.t2m ∗ SideRest S 1536#64 1544#64 1552#64 k.t1m ∗
    PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗ F2.Prove.View.irTailW S k ∗
    (k.t1m.bbase ↦₃₂* k.t1m.bits)

set_option maxRecDepth 4000 in
theorem kept_split [XHost] (M : LMap) (S B : BitVec 64) (k : KeptW) :
    keptCellsW M S B k = (MemoCells S (memoW k) ∗ KeptRest M S k) := by
  simp only [keptCellsW, T1MCells, T2MCells, x_split, side_split, MemoCells, memoW, KeptRest]
  ac_rfl

section
variable [XHost] {L2 : Lim2} {O : Outer L2} (K : CapCells O) (M : LMap)

/-- **The view without the eleven boundary words and the six words.** -/
def VBRest (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW O S B g) ∗ StoreRest B S g.w.img ∗ (BvarCells S g.w.tv.bv ∗ GenRest S g.w.tv.gen) ∗
    EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ KeptRest M S g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ K.rest S B σ g.o ∗
    ⌜F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝

set_option maxRecDepth 4000 in
/-- **The split**: the view without the boundary words is the six words and the rest. -/
theorem vbW_memo (S B : BitVec 64) (σ : St L2) (g : DG O) :
    VBW K M S B σ g = (MemoCells S (memoW g.w.kept) ∗ VBRest K M S B σ g) := by
  simp only [VBW, kept_split, VBRest]
  ac_rfl

end

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The six words in the flush interface `theFlushCMAt`.** -/
def theMemoCMAt (DFA : DeclFacts2At M L2) : MemoSplit (theFlushCMAt M F11 Front Lw L DFA) where
  memo _ _ _ g := memoW g.w.kept
  rest S B σ g := VBRest (capCellsCM F11 Front M Lw) M S B σ g
  vb_memo S B σ g := vbW_memo (capCellsCM F11 Front M Lw) M S B σ g

end

end ConLecheX86.F2.Prove.F9.FlushInst
