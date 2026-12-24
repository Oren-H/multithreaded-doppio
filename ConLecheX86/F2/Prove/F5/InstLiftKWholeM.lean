import ConLecheX86.F2.Prove.F5.InstLiftKDw
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.KeptNum

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F5.InstLiftK

variable [XHost]

section ViewM

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Compose.Bridge.KeptNum (numOf numOK setNum numAcc_of same_setNum)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

abbrev ilRestWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ ConLecheX86.Prove.Kept.LGCells S k.l ∗ LitCell S k.lr ∗
    DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ((S + 3840#64) ↦₆₄ k.irK48) ∗
    ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem ∗ (ConLecheX86.Hand.Kept.WkTab.doorLeft S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem)

set_option maxRecDepth 100000 in
omit [XHost] in
theorem keptCellsWM_il (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      (((S + 532#64) ↦₃₂ k.gen) ∗ ((S + 928#64) ↦₆₄ k.wb) ∗ (k.wb ↦₆₄* k.walk) ∗
        ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S (numOf k) ∗ memRegion (S + 3920#64) 8) ∗ ilRestWM M S k := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW ilRestWM ConLecheX86.F2.Prove.View.irTailW
  rw [ConLecheX86.F2.Compose.Bridge.KeptTblB.tblAll_split, ConLecheX86.F2.Prove.Kept.MemoTable.tblCells_split]
  unfold ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0
  rw [ConLecheX86.Hand.Kept.WkTab.doorCells_slot]
  ac_rfl

def ilViewWholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : ILView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  gen k := k.gen
  wb k := k.wb
  walk k := k.walk
  ilTop k := k.ilTop
  ilK k := k.ilK
  num k := numOf k
  numOk k := numOK k
  rest S _ k := ilRestWM M S k
  cells S B k := keptCellsWM_il M S B k
  ok h := ⟨h.1.walkLen, h.1.stamps, h.2.wfit⟩
  acc h := h.2.2.2.2.2.1
  numAcc h := numAcc_of h
  upd k g w a b c h := { setNum k c h with gen := g, walk := w, ilTop := a, ilK := b }
  upd_gen _ _ _ _ _ _ _ := rfl
  upd_wb _ _ _ _ _ _ _ := rfl
  upd_walk _ _ _ _ _ _ _ := rfl
  upd_top _ _ _ _ _ _ _ := rfl
  upd_k _ _ _ _ _ _ _ := rfl
  upd_num _ _ _ _ _ _ _ := rfl
  upd_rest _ _ _ _ _ _ _ _ _ := rfl
  upd_ok h hl hs _ := ⟨⟨h.1.krel, h.1.t89, h.1.t11, h.1.side, h.1.leqvVals, h.1.inst, hl, hs, h.1.lrel, h.1.lbound, h.1.hbound,
    h.1.lbvLen, h.1.lbvFit, h.1.lbvOK, h.1.geom⟩, { h.2 with mem := h.2.mem }⟩
  upd_geom k _ _ _ _ c h hl := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, same_setNum k c h⟩

end ViewM

section DwM

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (freshT dwT)
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F5.InstLift (instLiftC)

theorem instLiftKZ_whole_of_native_dwM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {nd mk : Nat} {entry : Int64} (hnd : 80 ≤ nd) (hmk : 48 + mk ≤ cStackSlack)
    (h : ∀ (st0 : Store) (tv0 : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.Img) (dd : Nat),
      (instLiftC (freshT (dwT (geomT (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) tv0)) st0) mk dd).Meets
        (dd + 16) entry) :
    (instLiftKZ T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  exact instLiftKZ_of_native_dw _ (ilViewWholeM M L) (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L)
    hnd hmk h

theorem tblInstLiftK_whole_of_native_dwM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {nd mk : Nat} {entry : Int64} (hnd : 80 ≤ nd) (hmk : 48 + mk ≤ cStackSlack)
    (h : ∀ (st0 : Store) (tv0 : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.Img) (dd : Nat),
      (instLiftC (freshT (dwT (geomT (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) tv0)) st0) mk dd).Meets
        (dd + 16) entry) :
    (ConLecheX86.F2.Prove.F11.Tbl.instLiftK T nd).Meets 0 entry :=
  instLiftKZ_whole_of_native_dwM M L T hV hnd hmk h

end DwM

end ConLecheX86.F2.Prove.F5.InstLiftK
