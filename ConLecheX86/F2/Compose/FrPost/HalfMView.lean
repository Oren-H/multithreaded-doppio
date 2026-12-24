import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.FrPost.PureWM
import ConLecheX86.F2.Prove.View.EntryCellsM
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small full_is)
open ConLecheX86.Prove.F0.LayoutM (lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT1M lgT2M)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.Model (Store)
open ConLecheX86.Prove.Store (StoreImg2 StoreTImg StoreCells2)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG topW)
open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)
open ConLecheX86.F2.Compose.FrPost.CellsM (ibEntryM)

namespace ConLecheX86.F2.Compose.FrPostM

variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

omit [XHost] in
theorem xmap_lo {M : LMap} {L : Nat} (hM : M.Is L) : C_XMAP_MINLOG ≤ M.xmapMaxLog := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]; decide

omit [XHost] in
/-- PAIR's, as `xmap_lo`. -/
theorem pair_lo {M : LMap} {L : Nat} (hM : M.Is L) : C_PAIR_MINLOG ≤ M.pairMaxLog := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]; decide

omit [XHost] in
/-- The side tables', as `xmap_lo`. -/
theorem side_lo {M : LMap} {L : Nat} (hM : M.Is L) : C_SIDE_MINLOG ≤ M.sideMaxLog := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]; decide

omit [XHost] in
/-- **Both maps keep each table's divisor plus its largest log under 47**. -/
theorem logs_hi {M : LMap} {L : Nat} (hM : M.Is L) :
    C_XMAP_DIVLOG + M.xmapMaxLog ≤ 47 ∧ C_PAIR_DIVLOG + M.pairMaxLog ≤ 47 ∧
      C_SIDE_DIVLOG + M.sideMaxLog ≤ 47 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨by decide, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]; decide)

omit [XHost] in
/-- **The layout's clamped log is the model's, over the map**. -/
theorem lgXM_eq {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) :
    lgXM M inl = ConLecheX86.F2.Prove.F0.LayoutMap.xLogAt M.xmapMaxLog inl := by
  rw [ConLecheX86.F2.Prove.F0.LayoutM.lgXM, ConLecheX86.F2.Prove.F0.LayoutMap.xLogAt]
  exact ConLecheX86.Prove.View.logOf_eq_clamp (by decide) (xmap_lo hM) (logs_hi hM).1 inl

omit [XHost] in
/-- PAIR's, as `lgXM_eq`. -/
theorem lgPairM_eq {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) :
    lgPairM M inl = ConLecheX86.F2.Prove.F0.LayoutMap.pairLogAt M.pairMaxLog inl := by
  rw [ConLecheX86.F2.Prove.F0.LayoutM.lgPairM, ConLecheX86.F2.Prove.F0.LayoutMap.pairLogAt]
  exact ConLecheX86.Prove.View.logOf_eq_clamp (by decide) (pair_lo hM) (logs_hi hM).2.1 inl

omit [XHost] in
/-- The side tables', as `lgXM_eq`. -/
theorem lgSideM_eq {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) :
    lgSideM M.toLMap inl = ConLecheX86.F2.Prove.F0.LayoutMap.sideLogAt M.sideMaxLog inl := by
  rw [ConLecheX86.Prove.F0.LayoutM.lgSideM, ConLecheX86.F2.Prove.F0.LayoutMap.sideLogAt]
  exact ConLecheX86.Prove.View.logOf_eq_clamp (by decide) (side_lo hM) (logs_hi hM).2.2 inl

omit [XHost] in
theorem keptEntry_logs {M : LMap} {L : Nat} (hM : M.Is L) (S : BitVec 64) (st : Store)
    (inl : Nat) (bt bf : BitVec 64) (lsp : List (BitVec 64))
    (l : ConLecheX86.Prove.Kept.LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    keptEntry M S (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inl).xLog
        (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inl).pairLog
        (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inl).sideLog (lgT1M M inl) (lgT2M M inl) bt bf lsp l li mi (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl) =
      keptEntry M S (lgXM M inl) (lgPairM M inl) (lgSideM M.toLMap inl) (lgT1M M inl) (lgT2M M inl)
        bt bf lsp l li mi (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl) := by
  rw [lgXM_eq hM inl, lgPairM_eq hM inl, lgSideM_eq hM inl]
  simp only [ConLecheX86.F2.Prove.F0.LayoutMap.initAt]

set_option maxHeartbeats 800000 in
theorem vw_entry {M : LMap} {L : Nat} (hM : M.Is L) (S B : BitVec 64) (σ : St L2) (inl : Nat) (st : Store)
    (img : StoreImg2) (vi : StoreTImg) (lsp : List (BitVec 64))
    (hs : List (BitVec 32))
    (wi : ConLecheX86.Prove.F1.PgView.LImg) (pins : BitVec 64)
    (l : ConLecheX86.Prove.Kept.LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (cg : ConLecheX86.Compose.OuterCap.CapG)
    (hpure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OFM (L2 := L2) M L) M S B σ
      (g0OfM M L S inl st img vi lsp hs wi pins l li mi cg)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (OFM (L2 := L2) M L) M S B σ
        (g0OfM M L S inl st img vi lsp hs wi pins l li mi cg) =
      (((S + 1256#64) ↦₆₄ ((envEntryM M S).eb + BitVec.ofNat 64 (8 * (envEntryM M S).et))) ∗
        StoreCells2 B S img ∗ ConLecheX86.F2.Prove.View.wT.cells S vi ∗
        EnvCellsR S (envEntryM M S) ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗
        ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B
          (keptEntry M S (lgXM M inl) (lgPairM M inl) (lgSideM M.toLMap inl) (lgT1M M inl) (lgT2M M inl)
            (ConLecheX86.Prove.F10.BiInit.boolW hs 67) (ConLecheX86.Prove.F10.BiInit.boolW hs 68) lsp l li mi (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl)) ∗
        (((S + 56#64) ↦₆₄ wi.c.slim) ∗ ((S + 64#64) ↦₆₄ wi.c.fuel) ∗ ((S + 1240#64) ↦₆₄ 0#64)) ∗
        ((ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ
              (ConLecheX86.Compose.FrPost.C16.pinsEntry S pins wi.sbase wi.sbuf M.cStrbuf) ∗
            ConLecheX86.F2.Compose.OuterF11M.cells M S B σ (ibEntryM M S)) ∗
          ⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M L σ cg⌝ ∗
            ConLecheX86.F2.Compose.OuterCap.capWords S cg)) := by
  have hfuel : BitVec.ofNat 64 wi.c.fuel.toNat = wi.c.fuel := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.VW, ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, eq_true hpure, pure_true, sepConj_emp]
  rw [show topW (OFM (L2 := L2) M L) S B (g0OfM M L S inl st img vi lsp hs wi pins l li mi cg) =
        (envEntryM M S).eb + BitVec.ofNat 64 (8 * (envEntryM M S).et) from rfl,
    show (g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).w.img = img from rfl,
    show (g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).w.tv = vi from rfl,
    show (g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).w.env = envEntryM M S from rfl,
    show (g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).w.hs = hs from rfl,
    show (g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).w.kept =
        keptEntry M S (lgXM M inl) (lgPairM M inl) (lgSideM M.toLMap inl) (lgT1M M inl) (lgT2M M inl)
          (ConLecheX86.Prove.F10.BiInit.boolW hs 67) (ConLecheX86.Prove.F10.BiInit.boolW hs 68) lsp l li mi (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl) from
      keptEntry_logs hM S st inl (ConLecheX86.Prove.F10.BiInit.boolW hs 67)
        (ConLecheX86.Prove.F10.BiInit.boolW hs 68) lsp l li mi,
    show ConLecheX86.Prove.F7.KnotWords S (g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).lim
        (g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).phi false =
        (((S + 56#64) ↦₆₄ wi.c.slim) ∗ ((S + 64#64) ↦₆₄ BitVec.ofNat 64 wi.c.fuel.toNat) ∗
          ((S + 1240#64) ↦₆₄ 0#64)) from rfl,
    hfuel, show (OFM (L2 := L2) M L).cells S B σ (g0OfM M L S inl st img vi lsp hs wi pins l li mi cg).o =
        (ConLecheX86.F2.Compose.OuterAll.C16.theOuter (outerM M) ConLecheX86.F2.Compose.OuterFront.outer).cells
            S B σ ((g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).o).1 ∗
          (ConLecheX86.F2.Compose.OuterCap.capOuterM M L).cells S B σ
            ((g0OfM (L2 := L2) M L S inl st img vi lsp hs wi pins l li mi cg).o).2 from rfl,
    ConLecheX86.F2.Compose.OuterAll.C16.theOuter_cells, ConLecheX86.F2.Compose.OuterFront.cells_eq,
    ConLecheX86.F2.Compose.OuterCap.capOuterM_cells]
  simp only [g0OfM, outerM, sepConj_emp]

theorem frontT_cells_openM (M : LMap) (S : BitVec 64)
    (vi : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) :
    (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.cells S vi =
      (ConLecheX86.F2.Prove.F10.BiInit.wholeT.V.cells S vi.1 ∗
        ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) vi.2) := rfl

end ConLecheX86.F2.Compose.FrPostM
