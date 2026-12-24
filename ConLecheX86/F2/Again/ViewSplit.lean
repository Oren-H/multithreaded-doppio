import ConLecheX86.F2.Again.EntryView
import ConLecheX86.F2.Again.OutTbl
import ConLecheX86.F2.Again.OutOuter
import ConLecheX86.F2.Compose.FrPost.SecondStart

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Isa.Loose
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small)
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (PureW VW)
open ConLecheX86.F2.Compose.FrPostM (g0OfM OFM)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj)
open ConLecheX86.Prove.F0.Layout (at')

namespace ConLecheX86.F2.Again

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

/-- What the view holds beside the store, the free stretches and the pure facts. `n` is the number of the limb space's words. -/
noncomputable def viewFixed (M : LMap) (S B : BitVec 64) (inl : Nat) (σ : St L2) (st : ConLecheX86.Model.Store) (hs : List (BitVec 32)) (a : CallArgs) (n : Nat) (wi : ConLecheX86.Prove.F1.PgView.LImg)
    (cg : ConLecheX86.Compose.OuterCap.CapG) : SepProp :=
  ((S + 1256#64) ↦₆₄ ((ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M S).eb + BitVec.ofNat 64 (8 * (ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M S).et))) ∗
    ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S (ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M S) ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗
    keptFixed M S (kE M S inl st hs a [] []) n ∗ ConLecheX86.Prove.F7.KnotWords S wi.c.slim wi.c.fuel.toNat false ∗
    pinsFixed S σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase [] M.cStrbuf) ∗
    ConLecheX86.F2.Compose.OuterF11M.cells (L2 := L2) M S B σ (ConLecheX86.F2.Compose.FrPost.CellsM.ibEntryM M S) ∗ ConLecheX86.F2.Compose.OuterCap.capWords S cg

/-- The stretches with any bytes: the limb space, the explicit stack, the entries of the questions asked later, STRBUF. -/
def FreeCells (M : LMap) (S : BitVec 64) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) (sb : BitVec 64) (sbuf : List (BitVec 8)) : SepProp :=
  (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S ↦₆₄* lsp) ∗ memRegion (at' S M.xstk) ((at' S (M.xstk + M.cXstk)).toNat - (at' S M.xstk).toNat) ∗ (X86WP.Heap.pointsToWords32 (S + 58720320#64) lw) ∗ (sb ↦ₛ sbuf)

theorem vw_eq (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2) (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) :
    VW O M S B σ g = ((S + 1256#64) ↦₆₄ (g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et))) ∗ (StoreCells2 B S g.w.img ∗ wT.cells S g.w.tv ∗ ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
      (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗ ⌜PureW O M S B σ g⌝)) := rfl

theorem outer_eq (M : LMap) (Lw : Nat) (S B : BitVec 64) (σ : St L2) (o1 : ConLecheX86.Compose.OuterPins.C16.PinsG) (o2 : ConLecheX86.Compose.OuterF11.IbG) (cg : ConLecheX86.Compose.OuterCap.CapG) :
    (OFM (L2 := L2) M Lw).cells S B σ ((o1, (o2, emp)), cg) =
      (ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ o1 ∗ (ConLecheX86.F2.Compose.OuterF11M.cells (L2 := L2) M S B σ o2 ∗ emp)) ∗
        (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ cg⌝ ∗ ConLecheX86.F2.Compose.OuterCap.capWords S cg) := rfl

/-- **The view, taken apart.** -/
theorem view_split (M : LMap) (Lw : Nat) (S B : BitVec 64) (inl : Nat) (σ : St L2) (st : ConLecheX86.Model.Store) (img : StoreImg2) (tv : StoreTImg) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) (hs : List (BitVec 32))
    (wi : ConLecheX86.Prove.F1.PgView.LImg) (a : CallArgs) (cg : ConLecheX86.Compose.OuterCap.CapG) :
    VW (OFM (L2 := L2) M Lw) M S B σ (gE M Lw S inl st img tv lsp lw hs wi a cg) =
      (⌜PureW (OFM (L2 := L2) M Lw) M S B σ (gE M Lw S inl st img tv lsp lw hs wi a cg)⌝ ∗
        (⌜ConLecheX86.F2.Compose.OuterPins.C16.PinsPure σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase wi.sbuf M.cStrbuf)⌝ ∗ ⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ cg⌝)) ∗
      ((StoreCells2 B S img ∗ wT.cells S tv) ∗ (FreeCells M S lsp lw wi.sbase wi.sbuf ∗ viewFixed M S B inl σ st hs a lsp.length wi cg)) := by
  have e1 := keptCells_split M S B (kE M S inl st hs a lsp lw)
  have e2 := pins_split S B σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase wi.sbuf M.cStrbuf)
  have e3 : keptFixed M S (kE M S inl st hs a lsp lw) lsp.length = keptFixed M S (kE M S inl st hs a [] []) lsp.length := rfl
  have e4 : pinsFixed S σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase wi.sbuf M.cStrbuf) = pinsFixed S σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase [] M.cStrbuf) := rfl
  have e5 : (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S ↦₆₄* (kE M S inl st hs a lsp lw).lsp) ∗
      (memRegion (kE M S inl st hs a lsp lw).mem.fr.xs.top ((kE M S inl st hs a lsp lw).mem.fr.xs.lim.toNat - (kE M S inl st hs a lsp lw).mem.fr.xs.top.toNat) ∗
        (X86WP.Heap.pointsToWords32 (S + 58720320#64) (kE M S inl st hs a lsp lw).mem.fr.later.ws)) =
      (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S ↦₆₄* lsp) ∗ (memRegion (at' S M.xstk) ((at' S (M.xstk + M.cXstk)).toNat - (at' S M.xstk).toNat) ∗
        (X86WP.Heap.pointsToWords32 (S + 58720320#64) lw)) := rfl
  have e6 : (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase wi.sbuf M.cStrbuf).g.sbase = wi.sbase := rfl
  have e7 : (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase wi.sbuf M.cStrbuf).g.sbuf = wi.sbuf := rfl
  have e8 : (kE M S inl st hs a lsp lw).lsp.length = lsp.length := rfl
  rw [e8, e3, e5] at e1
  rw [e4, e6, e7] at e2
  have f1 : (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).w.img = img := rfl
  have f2 : (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).w.tv = tv := rfl
  have f3 : (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).w.env = ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M S := rfl
  have f4 : (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).w.hs = hs := rfl
  have f5 : (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).w.kept = kE M S inl st hs a lsp lw := rfl
  have f6 : (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).lim = wi.c.slim := rfl
  have f7 : (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).phi = wi.c.fuel.toNat := rfl
  have f8 : (OFM (L2 := L2) M Lw).cells S B σ (gE (L2 := L2) M Lw S inl st img tv lsp lw hs wi a cg).o =
      (ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S a.pins wi.sbase wi.sbuf M.cStrbuf) ∗
        (ConLecheX86.F2.Compose.OuterF11M.cells (L2 := L2) M S B σ (ConLecheX86.F2.Compose.FrPost.CellsM.ibEntryM M S) ∗ emp)) ∗
        (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ cg⌝ ∗ ConLecheX86.F2.Compose.OuterCap.capWords S cg) := outer_eq M Lw S B σ _ _ cg
  rw [vw_eq, f8, f1, f2, f3, f4, f5, f6, f7, e1, e2]
  unfold viewFixed FreeCells
  rw [sepConj_emp]
  ac_rfl

/-- **The rest lies outside the bytes that may differ**, at the small map. -/
theorem viewFixed_out {p : Places} (L : Nat) (B : BitVec 64) (inl : Nat) (σ : St L2) (st : ConLecheX86.Model.Store) (hs : List (BitVec 32)) (a : CallArgs) (n : Nat)
    (wi : ConLecheX86.Prove.F1.PgView.LImg) (cg : ConLecheX86.Compose.OuterCap.CapG) (hS : ConLecheX86.Prove.F9.ClCheck.Wof a = p.S) (hnh : p.nh = hs.length) (hh : 4 * hs.length ≤ 2 ^ 64)
    (hib : p.ib = p.S + BitVec.ofNat 64 (small L).inst)
    (hn : p.n = 8 * (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (small L) inl + 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (small L) inl)) (hsz : σ.pst.buf.size ≤ 2 ^ 64)
    (hpin : ∀ x : BitVec 64, (x - a.pins).toNat < σ.pst.buf.size → ¬ InRegion p.W p.L x)
    (hcls : Supp (Kq p) (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes)) (htab : Supp (Kq p) ConLecheX86.Prove.PinsC16.PinTabs) :
    Supp (Kq p) (viewFixed (L2 := L2) (small L) p.S B inl σ st hs a n wi cg) := by
  have hL : (small L).LogsOK := ConLecheX86.F2.Prove.F0.LayoutMap.small_logsOK L
  unfold viewFixed
  refine supp_sepConj (wd 1256 _ (by decide)) <| supp_sepConj (env_out L) <| supp_sepConj (hs_out hs hnh hh) <| supp_sepConj ?_ <| supp_sepConj (knot_out _ _ _) <|
    supp_sepConj (pins_out σ a.pins wi.sbase [] _ hsz hpin hcls htab) <| supp_sepConj (ib_out L B σ) (cap_out cg)
  exact keptFixed_out L a inl n _ _ _ _ _ _ _ [] (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_xLog_le hL st inl) (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_pairLog_le hL st inl)
    (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_sideLog_le hL st inl) (ConLecheX86.F2.Compose.PinsM.HsuppPE.lgT1M_le _ _) (ConLecheX86.F2.Compose.PinsM.HsuppPE.lgT2M_le _ _) hS hib hn

end ConLecheX86.F2.Again
