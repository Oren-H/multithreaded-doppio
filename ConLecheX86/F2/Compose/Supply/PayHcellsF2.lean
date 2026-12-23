import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.Supply.PayHcellsStaged
import ConLecheX86.F2.Compose.FrPost.HcellsAtPrem
import ConLecheX86.F2.Compose.FrPost.HcellsPinPure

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
open ConLecheX86.F2.Compose.Supply.PayHcellsStaged (HcellsAtF2 HcapPinF2 HpaccPinHtF2 HpurePinF2)

namespace ConLecheX86.F2.Compose.Supply.PayHcellsF2

abbrev HpaccPinHtAtF2 : Prop :=
  ∀ [XHost] {L2 : ConLecheX86.Model.Lim2} {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    [HostOf code ConLecheX86.Text.Version14.rodata] (_hok : ElOK a) (g : OutJ a),
    FrCallJ code ro k0 k1 a →
    postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP (σTopJ5At (L2 := L2) (iniAt a) a g)
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf (mapOf a).cStrbuf)

abbrev HpurePinAtF2 : Prop :=
  ∀ [XHost] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (g : OutJ a),
    FrCallJ code ro k0 k1 a →
    postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OFM (mapOf a) (Lof a)) (mapOf a) (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
      (g0OfM (mapOf a) (Lof a) (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins
        (lZ (mapOf a) a) (liZ (mapOf a) a) (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size) (capGJ (mapOf a) (Wof a) a.b.size (Lof a)))

theorem hcells_atF2 : HcellsAtF2 := by
  intro _ _ _ _ _
  exact ConLecheX86.F2.Compose.FrPost.HcellsAtPrem.hcells_at

theorem hcap_pinF2 : HcapPinF2 := by
  intro _ L2 _ _ _ _ _
  exact ConLecheX86.F2.Compose.FrPost.HcellsPinPure.hcap_pin (L2 := L2)

theorem hpacc_pin_htF2 : HpaccPinHtAtF2 := by
  intro _ L2 _ _ _ _ _ _
  exact ConLecheX86.F2.Compose.FrPost.HcellsPinPure.hpacc_pin_ht (L2 := L2)

theorem hpure_pinF2 : HpurePinAtF2 := by
  intro _ _ _ _ _ _
  exact ConLecheX86.F2.Compose.FrPost.HcellsPinPure.hpure_pin

theorem pay_hcells_closed (h64 : System.Platform.numBits = 64) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      postCellsJ ConLecheX86.F2.Compose.Value.prelude3 (xgJ5 a) g (Wof a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
        ((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
              g.ids g.hi) ∗
          anyHeap := by
  intro _inst _host k0 k1 a g hc hf
  exact hcells_atF2 a hc.1 g hc
    (ConLecheX86.F2.Compose.FrPost.HPostDPrem.hpa_D a hc.2.2.2.2.2.2.2.2)
    (ConLecheX86.F2.Compose.FrPost.HPostDPrem.hpl_D a hc.2.2.2.2.2.2.2.2) rfl rfl
    (ConLecheX86.F2.Compose.FrPost.HPostDPrem.hlit_D g hf)
    (ConLecheX86.F2.Compose.FrPost.HPostDPrem.hsb_D g hf)
    (ConLecheX86.F2.Compose.FrPost.HPostDPrem.hxs_D g hf)
    (hpure_pinF2 g hc hf)
    (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.front_topJ5At (L2 := (mapOf a).lim2 a.b.size) h64 hc.1
      (iniAt a)
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.initAt_instance_store
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M) g
      hc.2.2.2.2.2.1 hf).2.2
    (hpacc_pin_htF2 hc.1 g hc hf)
    (hcap_pinF2 hc.1 g hc hf)

end ConLecheX86.F2.Compose.Supply.PayHcellsF2
