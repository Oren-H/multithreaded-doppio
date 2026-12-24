import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Hand.Kept.FrWsc

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.Kept.MemoTable

namespace ConLecheX86.Hand.Compose.WscKept

open ConLecheX86.F2.Prove.View (KeptW irTailW)

/-! ## 1. The tenant's address -/

/-- **The tenant's address is the contract's**: `at' S W_WSC` is `S + 37748736`. -/
theorem at_wsc (S : BitVec 64) :
    ConLecheX86.Prove.F0.Layout.at' S ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC = S + 37748736#64 := rfl

/-! ## 2. The kept image after a call of `wscoped` -/

/-- **The kept image after the call**: the walk's generation `g` and words `ws`, the table's tenant `f`. -/
def keptT (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) (f : FrWsc.Img) : KeptW :=
  { k with gen := g, walk := ws, mem := { k.mem with fr := { k.mem.fr with wsc := f } } }

/-- The last atom of the kept cells but the table's tenant: `S_IR_K48`, the memo code's cells, the zero side's mask
word and the other five tenants. -/
def irTailT (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ tblCells S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗
    FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
    FrXs.cells S k.mem.fr.xs ∗ FrCtx.cells S k.mem.fr.ctx ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

/-- **The last atom of the kept cells is the table's tenant's cells and the rest.** -/
theorem irTailW_split (S : BitVec 64) (k : KeptW) :
    irTailW S k = (irTailT S k ∗ FrWsc.cells S k.mem.fr.wsc) := by
  simp only [irTailW, tblAll, tblRest, frCells, irTailT]
  ac_rfl

theorem irTailT_keptT (S : BitVec 64) (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) (f : FrWsc.Img) :
    irTailT S (keptT k g ws f) = irTailT S k := rfl

theorem wsc_keptT (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) (f : FrWsc.Img) :
    (keptT k g ws f).mem.fr.wsc = f := rfl

/-- **The kept clause over the map after the call.** -/
theorem keptOK_T {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) {g : BitVec 32} {ws : List (BitVec 64)}
    {f : FrWsc.Img} (hl : ws.length = aWords) (hs : StampsLe g ws) (hf : FrWsc.OK fe σ f) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (keptT k g ws f) σ :=
  ⟨{ h.1 with walkLen := hl, stamps := hs },
    { h.2 with mem := ⟨h.2.mem.1, h.2.mem.2.1, h.2.mem.2.2.1, hf, h.2.mem.2.2.2.2⟩ }⟩

/-- **The kept memo field after the call is in its place.** -/
theorem memSame_T {k : KeptW} {g : BitVec 32} {ws : List (BitVec 64)} {f : FrWsc.Img}
    (hf : FrWsc.Same k.mem.fr.wsc f) : MemSame k.mem (keptT k g ws f).mem :=
  ⟨TblSame.refl k.mem, FrLpu.Same.refl _, FrLx.Same.refl _, hf, FrLlq.Same.refl _, FrPwm.Same.refl _,
    FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩

/-- The tenant's clause out of the kept clause over the map. -/
theorem ok_wsc {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : FrWsc.OK fe σ k.mem.fr.wsc :=
  h.2.mem.2.2.2.1

/-- The tenant's access facts out of the kept tables' over the map. -/
theorem acc_wsc [XHost] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {k : KeptW}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : FrWsc.Acc S k.mem.fr.wsc :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## 3. The kept cells but the walk's three and the table's tenant -/

section
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

/-- The kept tables' cells other than the walk's three and the table's tenant, over the map: `keptRestW` with
`irTailT` for its last atom. -/
abbrev keptRestT (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailT S k

end

end ConLecheX86.Hand.Compose.WscKept
