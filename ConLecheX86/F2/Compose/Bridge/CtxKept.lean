import ConLecheX86.F2.Compose.Bridge.KeptWhole
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Compose.Bridge.AbsKnotM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Prove.View.Laws.PutLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Ctx.CtxOpenC
import ConLecheX86.F2.Prove.Ctx.PlaceWrite
import ConLecheX86.Hand.Kept.FreeRange
import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.View
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.Kept.MemoTable

namespace ConLecheX86.F2.Compose.Bridge.CtxKept

/-! ## The image with another seventh tenant -/

/-- The kept cells other than the walk's three and the open context's. -/
def restCx (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ((S + 3840#64) ↦₆₄ k.irK48) ∗ tblCells S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗
    FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
    FrXs.cells S k.mem.fr.xs ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

/-- **The kept cells are the walk's three, the open context's and the rest.** -/
theorem keptCellsW_cx (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      restCx M S k ∗ ConLecheX86.F2.Prove.View.walkCellsW S k ∗ FrCtx.cells S k.mem.fr.ctx := by
  rw [ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split]
  simp only [ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Prove.View.irTailW, tblAll, tblRest, frCells, restCx]
  ac_rfl

def setCn (k : ConLecheX86.F2.Prove.View.KeptW) (c : FrCtx.Img) (n : ConLecheX86.F2.Prove.Walk.Wn.NumK) (w : BitVec 64) : ConLecheX86.F2.Prove.View.KeptW :=
  { k with irK48 := w, mem := { k.mem with fr := { k.mem.fr with ctx := c }, num := n } }

def restCn (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ tblCells0 S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗
    FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
    FrXs.cells S k.mem.fr.xs ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

theorem restCx_num (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    restCx M S k = restCn M S k ∗ ((S + 3840#64) ↦₆₄ k.irK48) ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S k.mem.num.1 := by
  simp only [restCx, restCn, tblCells_split]
  ac_rfl

theorem keptCellsW_cn (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      restCn M S k ∗ (((S + 3840#64) ↦₆₄ k.irK48) ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S k.mem.num.1) ∗ ConLecheX86.F2.Prove.View.walkCellsW S k ∗
        FrCtx.cells S k.mem.fr.ctx := by
  rw [keptCellsW_cx, restCx_num, sepConj_assoc]

theorem keptCellsW_close (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) (c : FrCtx.Img)
    (n : ConLecheX86.F2.Prove.Walk.Wn.NumK) (w : BitVec 64) (g : BitVec 32) (ws : List (BitVec 64)) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA (setCn k c n w) g ws) =
      restCn M S k ∗ (((S + 3840#64) ↦₆₄ w) ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S n.1) ∗ (((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ g) ∗ (k.wb ↦₆₄* ws)) ∗
        FrCtx.cells S c := by
  rw [keptCellsW_cn]; rfl

def restCd (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ tblCellsD S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗
    FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
    FrXs.cells S k.mem.fr.xs ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

theorem restCn_door (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    restCn M S k = ConLecheX86.Hand.Kept.WkTab.doorCells S ∗ restCd M S k := by
  simp only [restCn, restCd, tblCells0]
  ac_rfl

def setCq (k : ConLecheX86.F2.Prove.View.KeptW) (c : FrCtx.Img) (q : BitVec 32) : ConLecheX86.F2.Prove.View.KeptW :=
  { k with mem := { k.mem with fr := { k.mem.fr with ctx := c, xs := { k.mem.fr.xs with w := { k.mem.fr.xs.w with mqPlace := q } } } } }

/-- The single words' cells without the one at `S + 3744`: a word more in `HmW.cells` is a cell more here. -/
def restHm (S : BitVec 64) (w : HmWords) : SepProp :=
  ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32)) ∗ ((S + 3760#64) ↦₆₄ w.deepOpen) ∗ ((S + 3768#64) ↦₆₄ w.deepSeen) ∗ ((S + 3824#64) ↦₆₄ w.mqGate) ∗
    ((S + 3832#64) ↦₆₄ w.mqCred) ∗ ((S + 3848#64) ↦₆₄ w.headOn) ∗ ((S + 3752#64) ↦₆₄ w.sumOff)

theorem hmCells_mq (S : BitVec 64) (w : HmWords) : HmW.cells S w = ((S + 3744#64) ↦₃₂ w.mqPlace) ∗ restHm S w := by
  simp only [HmW.cells, restHm, sepConj_assoc]

/-- `restCx` without the word at `S + 3744`. -/
def restCq (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ((S + 3840#64) ↦₆₄ k.irK48) ∗ tblCells S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗
    FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
    FrXs.cntCells S k.mem.fr.xs ∗ FrXs.maskCells S k.mem.fr.xs ∗ FrXs.stkCells S k.mem.fr.xs ∗ restHm S k.mem.fr.xs.w ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

theorem restCx_mq (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    restCx M S k = restCq M S k ∗ ((S + 3744#64) ↦₃₂ k.mem.fr.xs.w.mqPlace) := by
  simp only [restCx, restCq, FrXs.cells, FrXs.tabCells, hmCells_mq]
  ac_rfl

/-- **The kept cells with the word at `S + 3744` apart.** -/
theorem keptCellsW_cq (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      restCq M S k ∗ ((S + 3744#64) ↦₃₂ k.mem.fr.xs.w.mqPlace) ∗ ConLecheX86.F2.Prove.View.walkCellsW S k ∗ FrCtx.cells S k.mem.fr.ctx := by
  rw [keptCellsW_cx, restCx_mq, sepConj_assoc]

/-- The kept cells behind `ctx_open`: the tenant and the word at `S + 3744`. -/
theorem keptCellsW_setCq (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) (c : FrCtx.Img) (q : BitVec 32) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (setCq k c q) =
      restCq M S k ∗ ((S + 3744#64) ↦₃₂ q) ∗ ConLecheX86.F2.Prove.View.walkCellsW S k ∗ FrCtx.cells S c := by
  rw [keptCellsW_cq]; rfl

/-! ## The clauses -/

/-- The tenants' clause at another seventh tenant and other names given. -/
theorem frOK_setCtx {fe : EnvV} {σ : RState} {f : FrImg} {c : FrCtx.Img} {o : List Handle} {l : List Nat} (h : FrOK fe σ f)
    (hc : FrCtx.OK fe { σ with opened := o, lows := l } c) : FrOK fe { σ with opened := o, lows := l } { f with ctx := c } :=
  ⟨h.1, h.2.1, h.2.2.1, FrLlq.OK.lsUp (σ := σ) (σ' := { σ with opened := o, lows := l }) h.2.2.2.1 (fun _ _ hu => hu),
    FrPwm.OK.lsUp (σ := σ) (σ' := { σ with opened := o, lows := l }) h.2.2.2.2.1 (fun _ _ hu => hu), h.2.2.2.2.2.1.of_hm rfl, hc,
    h.2.2.2.2.2.2.2.1.of_ask rfl, h.2.2.2.2.2.2.2.2⟩

theorem frOK_setCq {fe : EnvV} {σ : RState} {f : FrImg} {c : FrCtx.Img} {o : List Handle} {l : List Nat} {q : BitVec 32} (h : FrOK fe σ f)
    (hc : FrCtx.OK fe { σ with opened := o, lows := l, hm := { σ.hm with w := { σ.hm.w with mqPlace := q } } } c) :
    FrOK fe { σ with opened := o, lows := l, hm := { σ.hm with w := { σ.hm.w with mqPlace := q } } } { f with ctx := c, xs := { f.xs with w := { f.xs.w with mqPlace := q } } } :=
  ⟨h.1, h.2.1, h.2.2.1, FrLlq.OK.lsUp (σ := σ) (σ' := { σ with opened := o, lows := l, hm := { σ.hm with w := { σ.hm.w with mqPlace := q } } }) h.2.2.2.1 (fun _ _ hu => hu),
    FrPwm.OK.lsUp (σ := σ) (σ' := { σ with opened := o, lows := l, hm := { σ.hm with w := { σ.hm.w with mqPlace := q } } }) h.2.2.2.2.1 (fun _ _ hu => hu),
    by have h1 := h.2.2.2.2.2.1.setW { σ.hm.w with mqPlace := q }; rw [h.2.2.2.2.2.1.words] at h1; rw [h.2.2.2.2.2.1.words]; exact h1.of_hm rfl, hc,
    h.2.2.2.2.2.2.2.1.of_ask rfl, h.2.2.2.2.2.2.2.2⟩

theorem memSame_setCq (k : ConLecheX86.F2.Prove.View.KeptW) {c : FrCtx.Img} (q : BitVec 32) (h : FrCtx.Same k.mem.fr.ctx c) : MemSame k.mem (setCq k c q).mem :=
  ⟨TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _, FrLlq.Same.refl _, FrPwm.Same.refl _, ⟨rfl, rfl, rfl, rfl⟩, h, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩

theorem memSame_setCn (k : ConLecheX86.F2.Prove.View.KeptW) {c : FrCtx.Img} (n : ConLecheX86.F2.Prove.Walk.Wn.NumK) (w : BitVec 64) (h : FrCtx.Same k.mem.fr.ctx c) :
    MemSame k.mem (setCn k c n w).mem :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _, FrLlq.Same.refl _, FrPwm.Same.refl _, FrXs.Same.refl _, h, FrAsk.Same.refl _,
    FrHome.Same.refl _, FrLater.Same.refl _⟩

variable [XHost]

/-- The open context's clause out of the kept part. -/
theorem ctxOK_of {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : FrCtx.OK fe σ k.mem.fr.ctx := h.2.mem.2.2.2.2.2.2.2.1

/-- The sixth tenant's clause out of the kept part. -/
theorem xsOK_of {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : FrXs.OK fe σ k.mem.fr.xs := h.2.mem.2.2.2.2.2.2.1

/-- Its access facts out of the kept part's. -/
theorem ctxAcc_of {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW} (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    FrCtx.Acc S k.mem.fr.ctx := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := h
  exact hc.1

/-- Unit `v + 5` of a variable is no unit `g + 4` of a node, and no unit `g + 5` of another node. -/
theorem place_ne {st : Store} (hwf : st.WF2) {v : Nat} (hv : isFv st v = true) {g : Nat} {n : Node} (hg : st.node? g = some n) {k : Nat} (hk : k ≤ 5)
    (h : k ≠ 5 ∨ g ≠ v) : g + k ≠ v + 5 := by
  intro e
  have hE := isE_of_isFv hv
  rcases Nat.lt_trichotomy g v with h1 | h1 | h1
  · lia
  · rcases h with h | h
    · lia
    · exact h h1
  · rw [no_node_at45 hwf hE.1 hE.2 (j := g) h1 (by lia)] at hg
    exact nomatch hg

theorem keptOKW_open {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (hok : StoreImgOK2 σ.store img) {v : Handle} (hv : isFv σ.store v = true)
    {us' : List (BitVec 32)} (hlen : us'.length = img.us.length) (hus : ∀ j : Nat, j ≠ v + 5 → us'.getD j 0#32 = img.us.getD j 0#32)
    {o : List Handle} {l : List Nat} {c : FrCtx.Img} {q : BitVec 32}
    (hpl : ∀ (p : Nat) (w : Handle), o[p]? = some w → w ≠ 0 → isFv σ.store w = true ∧ (us'.getD (w + 5) 0#32).toNat = p)
    (hc : FrCtx.OK fe { σ with opened := o, lows := l, hm := { σ.hm with w := { σ.hm.w with mqPlace := q } } } c) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe { img with us := us' } (setCq k c q) { σ with opened := o, lows := l, hm := { σ.hm with w := { σ.hm.w with mqPlace := q } } } := by
  obtain ⟨h1, h2⟩ := h
  have hE := isE_of_isFv hv
  have hw : ConLecheX86.F2.Compose.Bridge.Kept.PutWords σ.store img.us us' := ⟨hlen, fun j => by
    by_cases hj : j = v + 5
    · exact .inr (.inr ⟨v, .inr hj, hE.1, hE.2⟩)
    · exact .inl (hus j hj)⟩
  have t := h1.krel.t12
  have unit : ∀ (g : Handle) {k : Nat}, IsE σ.store g → k ≤ 5 → (k ≠ 5 ∨ g ≠ v) → us'.getD (g + k) 0#32 = img.us.getD (g + k) 0#32 := fun g k hg hk hne => by
    obtain ⟨n, hn⟩ := hg
    exact hus _ (place_ne hok.wf2 hv hn hk hne)
  refine ⟨?_, { h2 with mem := ⟨h2.mem.1, frOK_setCq h2.mem.2 hc⟩ }⟩
  exact
    { h1 with
      krel :=
        ⟨{ t with
            t1 := fun g hg hs => by
              show σ.t1.get? g = _
              rw [unit g hg (by lia) (.inl (by lia))]; exact t.t1 g hg hs
            t2 := fun g hg hs => by
              show σ.t2.get? g = dec32 (w2hi σ.store us' g).toNat
              rw [w2hi_congr (st := σ.store) (us := img.us) rfl fun hf => unit g hg (by lia) (.inr fun e => by rw [e, hv] at hf; exact nomatch hf)]
              exact t.t2 g hg hs
            pl := hpl },
          h1.krel.x.congr rfl rfl, h1.krel.pair.congr rfl rfl rfl⟩
      t89 := ConLecheX86.F2.Compose.Bridge.Kept.T89Rel.putStep h1.t89 hok.wf2 rfl rfl rfl hw
      t11 := ConLecheX86.F2.Compose.Bridge.Kept.T11Rel.putStep h1.t11 hok.wf2 rfl rfl rfl hw
      side := ConLecheX86.Compose.LinkF8.SideRel.congr h1.side rfl rfl rfl
      lrel := h1.lrel.of_eq rfl rfl rfl }

/-! ## The store's other tables at `ctx_open` -/

/-- **The store's other tables as `ctx_open`'s contract takes them**: the two tables with their places, and the names' declaration words. Nothing is said of the made
nodes' cache words: a variable's last unit is its place. -/
abbrev viewO (vi0 : StoreTImg) : Tables2 := ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)

/-- **A write into a variable's last unit is nothing to them.** -/
theorem viewO_place (vi0 : StoreTImg) : ConLecheX86.F2.Prove.Ctx.VPlace (viewO vi0) := by
  intro st img vi h i T w hok hv hvk
  have hfv : isFv st h = true := by unfold isFv; rw [ConLecheX86.Link.node?_of_viewE hv]
  have hE := isE_of_isFv hfv
  have hs : ConLecheX86.F2.Compose.Bridge.Kept.StorePut st st img { img with us := img.us.set (h + 5) w } :=
    ⟨rfl, rfl, ConLecheX86.F2.Compose.Bridge.Kept.putWords_set (ConLecheX86.F2.Compose.Bridge.Kept.putWords_refl _ _) hE.1 hE.2 (.inr rfl) w⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hvk
  refine ⟨⟨ConLecheX86.F2.Prove.View.law_t_put h1 hok (ConLecheX86.F2.Prove.Ctx.PlaceWrite.place_ok hok hv w) hs, h2⟩, fun g hg => ?_⟩
  have h4 := h3 g hg
  have hn : ∃ x, st.node? g = some (.n x) := by
    cases hx : st.viewN? g with
    | none =>
      have h0 : st.decodeN g = none := by rw [Store.decodeN.eq_def, hx]
      rw [h0] at hg; cases hg
    | some x =>
      refine ⟨x, ?_⟩
      unfold Store.viewN? at hx
      split at hx
      · rename_i y hn; cases hx; exact hn
      · cases hx
  obtain ⟨x, hx⟩ := hn
  show (u64At (img.us.set (h + 5) w) (g + 4)).toNat % 2 ^ 32 = 0 ↔ _
  rw [ConLecheX86.F2.Prove.View.put_w2 hok hs hx]
  exact h4

end ConLecheX86.F2.Compose.Bridge.CtxKept
