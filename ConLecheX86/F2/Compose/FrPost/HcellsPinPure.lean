import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.FrPost.FrontTopJ5At
import ConLecheX86.F2.Compose.FrPost.GhostAt
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.View.InitKeptOKM
import ConLecheX86.F2.Compose.FrPost.PaccHt
import ConLecheX86.F2.Compose.FrPost.PureTopJ5Call
import ConLecheX86.F2.Compose.FrPost.HalfB
import ConLecheX86.F2.Compose.FrPost.InstAccJ5
import ConLecheX86.F2.Compose.FrPost.PaccHtText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open Kraken.X64.Parser
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.Compose.FrPost (pinTabRuns RunsInImage)

namespace ConLecheX86.F2.Compose.FrPost.HcellsPinPure

variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

/-! ## The six theorems -/

theorem hrs_pin (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a) (hok : ElOK a) :
    (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := L2)
        (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g).rs =
      ConLecheX86.F2.Prove.F0.LayoutMap.initAt (mapOf a) g.p3.st a.b.size :=
  congrArg (fun M => ConLecheX86.F2.Prove.F0.LayoutMap.initAt M g.p3.st a.b.size)
    (ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok)

theorem hfv_pin (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a) (hok : ElOK a) :
    fvW (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := L2)
        (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g) =
      ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty
        (ConLecheX86.F2.Compose.FrPost.FrontTopJ5.wkTopM (mapOf a)).names :=
  congrArg
    (fun M => ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5.wkTopM M).names)
    (ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok)

theorem hstore_pin (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a) :
    (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := L2)
        (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g).rs.store = g.p3.st :=
  ConLecheX86.F2.Prove.F0.LayoutMap.initAt_store (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M g.p3.st a.b.size

theorem hcap_pin {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a)
    (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    ConLecheX86.F2.Compose.OuterCap.CapPureM (mapOf a) (Lof a)
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := L2)
        (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g)
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapOf a) (Wof a) a.b.size (Lof a)) :=
  ConLecheX86.F2.Compose.FrPost.HalfB.capPureM_of_postJ5 a hok g (Wof a)
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) hg
    (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := L2)
      (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g) (hstore_pin a g) (Wof a)
    a.b.size (Lof a)

theorem hpure_pin {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW
      (ConLecheX86.F2.Compose.FrPostM.OFM (mapOf a) (Lof a)) (mapOf a) (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size)
        (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g)
      (ConLecheX86.F2.Compose.FrPostM.g0OfM (mapOf a) (Lof a) (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2
        g.hs g.wi a.pins (ConLecheX86.F2.Compose.FrPost.CellsHalfJ5.lZ (mapOf a) a)
        (ConLecheX86.F2.Compose.FrPost.CellsHalfJ5.liZ (mapOf a) a)
        (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) a.b.size)
        (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapOf a) (Wof a) a.b.size (Lof a))) :=
  ConLecheX86.F2.Compose.FrPost.PureTopJ5Call.pureW_topJ5_call hc
    (ConLecheX86.F2.Prove.ViewM.keptOKWEntryM_of_is (mapOf_is hc.1)) g
    (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size)
      (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g) a.pins
    (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapOf a) (Wof a) a.b.size (Lof a))
    (hrs_pin a g hc.1) (hfv_pin a g hc.1) hg
    (ConLecheX86.Hand.KeptTblEntry.tblGeom_entry (mapOf a) (Lof a) (mapOf_is hc.1) (Wof a) a.b.size
      (ConLecheX86.Prove.F9.FrPreLCells.wal_of_call a hc.2.2.2.2.1 hc.2.1)
      (ConLecheX86.F2.Prove.F9.ClEnvGeomM.wEnd_of_call hc.2.1 hc.1 hc.2.2.2.2.1))
    (ConLecheX86.F2.Compose.FrPost.InstAccJ5.tblAcc_entry a hc.1 hc.2.2.2.2.2.2.2.1.2.2.2.1
      (ConLecheX86.F2.Prove.F9.ClEnvGeomM.wEnd_of_call hc.2.1 hc.1 hc.2.2.2.2.1)
      (ConLecheX86.Prove.F9.FrPreLCells.wal_of_call a hc.2.2.2.2.1 hc.2.1))

theorem hpacc_pin_ht {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    [ConLecheX86.Compose.HostOf code ConLecheX86.Text.Version29.rodata] (hok : ElOK a)
    (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := L2)
        (ConLecheX86.F2.Compose.FrPost.GhostAt.iniAt a) a g)
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf (mapOf a).cStrbuf) :=
  ConLecheX86.F2.Compose.FrPost.PaccHt.pinsAccP_entry_init_c16_ht hc.2.1 hok hc.2.2.2.2.2.2.2.1 rfl
    (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.1
    (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf
    (ConLecheX86.F2.Compose.FrPost.PaccHt.pinTabsRd_of_hostOf (code := code))

end ConLecheX86.F2.Compose.FrPost.HcellsPinPure
