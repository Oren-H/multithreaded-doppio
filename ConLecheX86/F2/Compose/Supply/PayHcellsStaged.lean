import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.Prove.PinsC16.Compose.FrPost.PinsCells
import ConLecheX86.F2.Compose.FrPost.HPostDPrem
import ConLecheX86.F2.Compose.FrPost.FrontTopJ5AtTop
import ConLecheX86.F2.Compose.FrPost.FrontTopJ5At
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ
import ConLecheX86.F2.Compose.FrPost.GhostAt
import ConLecheX86.F2.Compose.Supply.HclImcMAt
import ConLecheX86.F2.Compose.FrPost.HalfMT
import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.FrPost.PartCellsHalfJ5
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Compose.ValueFamilyM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open Kraken.X64.Parser
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5 capGJ)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ)
open ConLecheX86.F2.Compose.FrPost.GhostAt (OutJ iniAt qAt)
open ConLecheX86.F2.Compose.FrPost.FrontTopJ5At (σTopJ5At)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPostM (OFM g0OfM)
open ConLecheX86.F2.Compose.FrPost.PartCellsHalfJ5 (lZ liZ)

namespace ConLecheX86.F2.Compose.Supply.PayHcellsStaged

abbrev HcellsAtF2 : Prop :=
  ∀ [XHost] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (_hok : ElOK a) (g : OutJ a),
    FrCallJ code ro k0 k1 a →
    ConLecheX86.Hand.Own.Weak.pnA = a.pins →
    BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen = BitVec.ofNat 64 a.pb.size →
    (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g).pst = ConLecheX86.Model.Pins.pnInit a.pb →
    (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g).pins = ConLecheX86.Model.Pins.pinsOfBuf a.pb →
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).lit = 0#64 →
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf.length = (mapOf a).cStrbuf →
    ((g.wi : ConLecheX86.Prove.F1.PgView.LImg).xB = ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk ∧
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).xlim =
        ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk)) →
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OFM (L2 := (mapOf a).lim2 a.b.size) (mapOf a) (Lof a))
      (mapOf a) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
      (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
      (g0OfM (L2 := (mapOf a).lim2 a.b.size) (mapOf a) (Lof a) (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2
        g.hs g.wi a.pins (lZ (mapOf a) a) (liZ (mapOf a) a) (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size) (capGJ (mapOf a) (Wof a) a.b.size (Lof a))) →
    ConLecheX86.Link.InlineOK
      (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g).rs.store
      (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g).inl.1
      (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g).inl.2 →
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP
      (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf (mapOf a).cStrbuf) →
    ConLecheX86.F2.Compose.OuterCap.CapPureM (mapOf a) (Lof a)
      (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
      (capGJ (mapOf a) (Wof a) a.b.size (Lof a)) →
    postCellsJ ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
      ((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (qAt a g).d (qAt a g).σ0 (qAt a g).g0 ∗
            ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) (qAt a g).ob (qAt a g).os) ∗
          ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
            g.ids g.hi) ∗
        anyHeap

abbrev HcapPinF2 : Prop :=
  ∀ [XHost] {L2 : ConLecheX86.Model.Lim2} {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (_hok : ElOK a)
    (g : OutJ a),
    FrCallJ code ro k0 k1 a →
    postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    ConLecheX86.F2.Compose.OuterCap.CapPureM (mapOf a) (Lof a)
      (σTopJ5At (L2 := L2) (iniAt a) a g) (capGJ (mapOf a) (Wof a) a.b.size (Lof a))

abbrev HpurePinF2 : Prop :=
  ∀ [XHost] {L2 : ConLecheX86.Model.Lim2} {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (g : OutJ a),
    FrCallJ code ro k0 k1 a →
    postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OFM (mapOf a) (Lof a)) (mapOf a) (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (σTopJ5At (L2 := L2) (iniAt a) a g)
      (g0OfM (mapOf a) (Lof a) (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins
        (lZ (mapOf a) a) (liZ (mapOf a) a) (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size) (capGJ (mapOf a) (Wof a) a.b.size (Lof a)))

abbrev HpaccPinHtF2 : Prop :=
  ∀ [XHost] {L2 : ConLecheX86.Model.Lim2} {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    [HostOf code ConLecheX86.Text.Version14.rodata] (_hok : ElOK a) (g : OutJ a),
    FrCallJ code ro k0 k1 a →
    postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP (σTopJ5At (L2 := L2) (iniAt a) a g)
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf (mapOf a).cStrbuf)

end ConLecheX86.F2.Compose.Supply.PayHcellsStaged
