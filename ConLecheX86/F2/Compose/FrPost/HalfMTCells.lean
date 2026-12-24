import ConLecheX86.F2.Compose.FrPost.HalfMView
import ConLecheX86.F2.Compose.FrPost.CellsMEntry
import ConLecheX86.F2.Compose.FrPost.PinsCellsC16M
import ConLecheX86.F2.Compose.FrPost.HalfMKept
import ConLecheX86.F2.Compose.FrPost.HalfMT
import ConLecheX86.Hand.Kept.TblHead
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small full_is)
open ConLecheX86.Model (Store)
open ConLecheX86.Model.Pins (pnInit pinsOfBuf)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG topW)

namespace ConLecheX86.F2.Compose.FrPostM.HalfMT
open ConLecheX86.F2.Compose.FrPostM

variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem cells_halfT {M : LMap} {L : Nat} (hM : M.Is L) {H : ConLecheX86.F2.Prove.F10.Prep.HoistSpec}
    {preB : List (BitVec 8)} (a : ConLecheX86.Check.CallArgs) (B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F10.FrMainC16.Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (σ : St L2) (st : Store) (l : ConLecheX86.Prove.Kept.LImg) (hgen : l.gen = 1)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (hW : (ConLecheX86.Prove.F9.ClCheck.Wof a).toNat + M.endB ≤ 2 ^ 64)
    (hal : (ConLecheX86.Prove.F9.ClCheck.Wof a).toNat % 8 = 0)
    (hp : a.pb.size < 2 ^ 64) (hlen : a.pb.size < 2 ^ 64)
    (hpa : ConLecheX86.Hand.Own.Weak.pnA = a.pins)
    (hpl : BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen = BitVec.ofNat 64 a.pb.size)
    (hpst : σ.pst = pnInit a.pb) (hpins : σ.pins = pinsOfBuf a.pb)
    (hlit : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).lit = 0#64)
    (hsb : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf.length = M.cStrbuf)
    (hxB : mi.fr.xs.top = (g.wi : ConLecheX86.Prove.F1.PgView.LImg).xB)
    (hxl : mi.fr.xs.lim = (g.wi : ConLecheX86.Prove.F1.PgView.LImg).xlim)
    (cg : ConLecheX86.Compose.OuterCap.CapG)
    (hpure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OFM (L2 := L2) M L) M
      (ConLecheX86.Prove.F9.ClCheck.Wof a) B σ
      (g0OfM M L (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins l li mi cg))
    (hinl : ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2)
    (hpacc : ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (ConLecheX86.Prove.F9.ClCheck.Wof a) a.pins
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf M.cStrbuf))
    (hcap : ConLecheX86.F2.Compose.OuterCap.CapPureM M L σ cg) (hsm : x.sm = cg.small) :
    ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN preB x g (ConLecheX86.Prove.F9.ClCheck.Wof a) B ∗
      ConLecheX86.Compose.FrPostM.keptEntryExtraM M.toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) l li ∗
      ConLecheX86.Hand.Kept.TblHead.tblNS (ConLecheX86.Prove.F9.ClCheck.Wof a) mi ∗
      ConLecheX86.F2.Compose.OuterCap.capWordsNS (ConLecheX86.Prove.F9.ClCheck.Wof a) cg ∗
      FrF5K M a ⊢
      (((ConLecheX86.Prove.F1.Decl.DeclCells (ConLecheX86.Prove.F9.ClCheck.Wof a)
            ((ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf).d g.wi) ∗
          ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (OFM (L2 := L2) M L) M (ConLecheX86.Prove.F9.ClCheck.Wof a) B σ
            (g0OfM M L (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins
              l li mi cg)) ∗
        ConLecheX86.Prove.F9.Decl.OrderCells (ConLecheX86.Prove.F9.ClCheck.Wof a) x.o.ob
          (g.ord.map (BitVec.ofNat 32))) ∗ XT H (ConLecheX86.Prove.F9.ClCheck.Wof a) g.ids g.hi) ∗ anyHeap := by
  unfold XT
  refine ConLecheX86.F2.Compose.FrPost.PostJ.cells_drop_small ?_
  rw [hsm, sepConj_left_comm _ (ConLecheX86.Compose.FrPostM.keptEntryExtraM _ _ _ _), sepConj_left_comm _ (ConLecheX86.Hand.Kept.TblHead.tblNS _ _),
    ← sepConj_assoc _ (ConLecheX86.F2.Compose.OuterCap.capWordsNS _ _), ← ConLecheX86.F2.Compose.OuterCap.capWords_small]
  generalize hS : ConLecheX86.Prove.F9.ClCheck.Wof a = S at hW hal hpure hpacc ⊢
  have hF : FrF5K M a = FrLayout5K M S a.b.size ∗ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap := by
    rw [FrF5K, hS]
  rw [hF]
  simp only [ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ0]
  generalize hwi : (g.wi : ConLecheX86.Prove.F1.PgView.LImg) = wi at hlit hsb hxB hxl hpure hpacc ⊢
  rw [show (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf).cells S wi =
      (ConLecheX86.Prove.F1.PgView.LCells S wi ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 M.cStrbuf)) from rfl]
  rw [vw_entry hM S B σ a.b.size st g.img g.vi.1 g.vi.2 g.hs wi a.pins l li mi cg hpure,
    X86WP.Heap.pure_sepConj_of_true hcap,
    ConLecheX86.Compose.FrPost.order_open S x.o.ob g.ord]
  have hE := ConLecheX86.F2.Compose.FrPost.CellsM.env_entry_cells hM S
  have hK := kept_entry_cells hM S B a.b.size (ConLecheX86.Prove.F10.BiInit.boolW g.hs 67)
    (ConLecheX86.Prove.F10.BiInit.boolW g.hs 68) g.vi.2 l hgen li mi
  rw [ConLecheX86.Hand.Kept.TblHead.tblAll_eq_stk, ConLecheX86.Hand.Kept.FrXs.stkCells, hxB, hxl,
    show memRegion wi.xB (wi.xlim.toNat - wi.xB.toNat) = memRegion wi.xB wi.xcap from rfl] at hK
  have hI := ConLecheX86.F2.Compose.FrPost.CellsM.ib_entry_cells (L2 := L2) hM S B σ hW hal
  have hP := ConLecheX86.F2.Compose.FrPost.C16M.pins_entry_cells hM S B a.pins wi.sbase wi.sbuf a.pb σ
    hpst hpins hW hp hlen hsb hinl hpacc
  rw [show ConLecheX86.Model.Layout.S_PN_BASE = S_PN_BASE from rfl,
    show ConLecheX86.Model.Layout.W_PN = W_PN from rfl,
    show ConLecheX86.Model.Layout.S_PN_SLOT = S_PN_SLOT from rfl,
    show ConLecheX86.Model.Layout.C_PN = C_PN from rfl] at hP
  simp only [ConLecheX86.Prove.Nat.Node.BoolCells] at hK
  rw [frLayout5_split]
  generalize hGE : (cellsAt S [(S_OVLREC_TOP, at' S W_OVLREC), (S_OVLREC_BASE, at' S W_OVLREC),
      (S_OVL_BASE, at' S W_OVL), (S_OVLMAP_BASE, at' S W_OVLMAP), (S_ENV_BASE, at' S M.env),
      (S_ENV_LIMIT, at' S (M.env + M.cEnv)), (S_ENV_TOP, at' S (M.env + EL_ENV_FIRST))] ∗
    cellsAt S [(S_OVL_N, 0#64)] ∗
    zeroAreas S [(W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (W_OVLREC, C_OVLREC),
      (M.env, M.cEnv)]) = GE at hE ⊢
  generalize hGK : keptGroupM M S a.b.size = GK at hK ⊢
  generalize hGI : (cellsAt S [(S_IB_BASE, at' S M.ib), (S_IB_TOP, at' S M.ib),
      (S_IB_LIMIT, at' S (M.ib + M.cIb))] ∗ zeroAreas S [(M.ib, M.cIb)]) = GI at hI ⊢
  simp only [ConLecheX86.F2.Prove.F10.BiInit.BiCells, frontT_cells_openM,
    ConLecheX86.Prove.F10.BiInit.HCells, ConLecheX86.Prove.F1.PgView.LCells,
    ConLecheX86.Prove.F1.Obj.ObjCells, ConLecheX86.Prove.F10.Prep.OrderCells,
    ConLecheX86.Prove.Store.pointsToWords32_append, List.length_map, ConLecheX86.Compose.FrPost.FrRO, hpa, hpl,
    hlit]
  have hmono := sepConj_mono_left (Q :=
      ConLecheX86.Prove.F10.BiInit.RoCells x.bi.ws x.bi.bs ∗ ConLecheX86.F2.Compose.FrPost.IdCellsN.IdCellsN S g.ids ∗
      ConLecheX86.F2.Prove.F10.FrMainC16.Fixed preB x S ∗ ((S + 1104#64) ↦₆₄ 5#64) ∗ H.cells S g.hi ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.o.ob + BitVec.ofNat 64 (4 * g.ord.length))
        (x.o.cells.drop g.ord.length) ∗
      ((S + 1280#64) ↦₆₄* wi.lr) ∗
      ConLecheX86.Prove.F1.Obj.AreaCells S 760 768 wi.c.LA ∗
      ConLecheX86.Prove.F1.Obj.AreaCells S 784 792 wi.c.IA ∗
      ConLecheX86.Prove.F1.Obj.AreaCells S 808 816 wi.c.RA ∗
      ((S + 752#64) ↦₆₄ wi.c.LA.b) ∗ ((S + 776#64) ↦₆₄ wi.c.IA.b) ∗ ((S + 800#64) ↦₆₄ wi.c.RA.b) ∗
      ((S + 824#64) ↦₆₄ wi.ob) ∗ ((S + 832#64) ↦₆₄ (wi.ob + BitVec.ofNat 64 (8 * wi.ow.length))) ∗
      (wi.ob ↦₆₄* wi.ow) ∗ anyHeap)
    (sepConj_mono hE (sepConj_mono hK (sepConj_mono hI (sepConj_mono hP (entails_refl
      (ConLecheX86.F2.Compose.OuterCap.capWords S cg ∗
        ConLecheX86.Prove.F1.Decl.DeclCells S ((ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf).d wi) ∗
        ConLecheX86.Prove.Store.StoreCells2 B S g.img ∗ ConLecheX86.F2.Prove.F10.BiInit.wholeT.V.cells S g.vi.1 ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.hs ∗
        ((S + 56#64) ↦₆₄ wi.c.slim) ∗ ((S + 64#64) ↦₆₄ wi.c.fuel) ∗ cellsAt S [(S_EAGER, 0#64)] ∗
        ((S + 1192#64) ↦₆₄ x.o.ob) ∗ ((S + 1200#64) ↦₆₄ BitVec.ofNat 64 g.ord.length) ∗
        ConLecheX86.Prove.Store.pointsToWords32 x.o.ob (g.ord.map (BitVec.ofNat 32))))))))
  refine entails_trans (by xent) (entails_trans hmono ?_)
  refine entails_trans (Entails.of_eq (ConLecheX86.Compose.FrPost.drop_three _ _ _ _ _ _ _ _)) ?_
  refine entails_trans (ConLecheX86.Compose.FrPostM.HalfMT.keep_ids S g.ids)
    (sepConj_mono_left (sepConj_mono ?_ (entails_refl _)))
  refine Entails.of_eq ?_
  rw [show cellsAt S [(S_EAGER, 0#64)] = ((S + 1240#64) ↦₆₄ 0#64) from ConLecheX86.Compose.FrPost.tower_cell S]
  exact ConLecheX86.Compose.FrPostM.perm_viewC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end ConLecheX86.F2.Compose.FrPostM.HalfMT
