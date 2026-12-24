import ConLecheX86.F2.Compose.FrPost.HalfMTCells
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Model (Store)
open ConLecheX86.Model.Pins (pnInit pinsOfBuf)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

namespace ConLecheX86.F2.Compose.FrPost.HalfBT

variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

theorem cells_half_tablesT {M : LMap} {L : Nat} (hM : M.Is L) {H : ConLecheX86.F2.Prove.F10.Prep.HoistSpec}
    {preB : List (BitVec 8)} (a : ConLecheX86.Check.CallArgs) (B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F10.FrMainC16.Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (σ : St L2) (st : Store) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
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
    (hpure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (ConLecheX86.F2.Compose.FrPostM.OFM (L2 := L2) M L) M
      (ConLecheX86.Prove.F9.ClCheck.Wof a) B σ
      (ConLecheX86.F2.Compose.FrPostM.g0OfM M L (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins (lZ M a) (liZ M a) mi cg))
    (hinl : ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2)
    (hpacc : ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (ConLecheX86.Prove.F9.ClCheck.Wof a) a.pins
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf M.cStrbuf))
    (hcap : ConLecheX86.F2.Compose.OuterCap.CapPureM M L σ cg) (hsm : x.sm = cg.small) :
    ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN preB x g (ConLecheX86.Prove.F9.ClCheck.Wof a) B ∗
      ConLecheX86.Compose.FrPostM.keptEntryExtraM M.toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) (lZ M a) (liZ M a) ∗
      ConLecheX86.Hand.Kept.TblHead.tblNS (ConLecheX86.Prove.F9.ClCheck.Wof a) mi ∗
      ConLecheX86.F2.Compose.OuterCap.capWordsNS (ConLecheX86.Prove.F9.ClCheck.Wof a) cg ∗
      ConLecheX86.F2.Compose.FrPostM.FrF5K M a ⊢
      (((ConLecheX86.Prove.F1.Decl.DeclCells (ConLecheX86.Prove.F9.ClCheck.Wof a)
            ((ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf).d g.wi) ∗
          ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (ConLecheX86.F2.Compose.FrPostM.OFM (L2 := L2) M L) M (ConLecheX86.Prove.F9.ClCheck.Wof a) B σ
            (ConLecheX86.F2.Compose.FrPostM.g0OfM M L (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins
              (lZ M a) (liZ M a) mi cg)) ∗
        ConLecheX86.Prove.F9.Decl.OrderCells (ConLecheX86.Prove.F9.ClCheck.Wof a) x.o.ob
          (g.ord.map (BitVec.ofNat 32))) ∗ ConLecheX86.F2.Compose.FrPostM.HalfMT.XT H (ConLecheX86.Prove.F9.ClCheck.Wof a) g.ids g.hi) ∗ anyHeap :=
  ConLecheX86.F2.Compose.FrPostM.HalfMT.cells_halfT hM a B x g σ st (lZ M a) rfl (liZ M a) mi
    hW hal hp hlen hpa hpl hpst hpins hlit hsb hxB hxl cg hpure hinl hpacc hcap hsm

end ConLecheX86.F2.Compose.FrPost.HalfBT
