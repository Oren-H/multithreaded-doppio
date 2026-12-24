import ConLecheX86.F2.Compose.FrPost.CellsTwinAt
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.HalfBT
import ConLecheX86.F2.Compose.FrPost.PostJ5Cap
import ConLecheX86.F2.Compose.FrPost.FrontEnvE
import ConLecheX86.F2.Compose.FrPost.HPostD
import ConLecheX86.F2.Compose.FrPost.GhostAt
import ConLecheX86.F2.Compose.ValuePrelude

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open Kraken.X64.Parser
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M mapAtOf_ok)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPostM (OFM g0OfM)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)
open ConLecheX86.F2.Compose.FrPost.GhostAt (OutJ iniAt qAt)
open ConLecheX86.F2.Compose.FrPost.CellsTwinAt (half_right_of_eqs_atM)

namespace ConLecheX86.F2.Compose.FrPost.HcellsAtPrem

variable [XHost]

omit [XHost] in
/-- **The call's length, read off its `MapAt`**. -/
theorem mapAtOf_Lw {a : CallArgs} (h : ElOK a) : (mapAtOf a).Lw = Lof a := by
  rw [mapAtOf_ok h]

/-- **The ghost as a family of the map and the length**, at the block's own data and the kept memo tables' entry
image `tblEntry`; the interface's limits are the map's, `M.lim2 a.b.size`. -/
noncomputable def gFam (a : CallArgs) (g : OutJ a) (M : LMap) (L : Nat) :
    ConLecheX86.F2.Prove.F9.IfaceWhole.DG (OFM (L2 := M.lim2 a.b.size) M L) :=
  g0OfM M L (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins
    (lZ M a) (liZ M a)
    (ConLecheX86.Hand.KeptTblEntry.tblEntry M (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size)
    (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ M (Wof a) a.b.size (Lof a))

/-- **`gFam` at the twin's map IS `qAt`'s `g0` field** -- the `hg0` argument of step 3. -/
theorem gFam_qAt (a : CallArgs) (g : OutJ a) :
    (qAt a g).g0 = gFam a g (mapAtOf a).M (mapAtOf a).Lw :=
  ConLecheX86.F2.Compose.FrPost.CellsTwinAt.qAt_g0 a g

theorem hcells_at {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (hok : ElOK a) (g : OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a)
    (hpa : ConLecheX86.Hand.Own.Weak.pnA = a.pins)
    (hpl : BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen = BitVec.ofNat 64 a.pb.size)
    (hpst : (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size)
        (iniAt a) a g).pst = ConLecheX86.Model.Pins.pnInit a.pb)
    (hpins : (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size)
        (iniAt a) a g).pins = ConLecheX86.Model.Pins.pinsOfBuf a.pb)
    (hlit : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).lit = 0#64)
    (hsb : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf.length = (mapOf a).cStrbuf)
    (hxs : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).xB = ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk ∧
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).xlim =
        ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk))
    (hpure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OFM (L2 := (mapOf a).lim2 a.b.size) (mapOf a) (Lof a))
      (mapOf a) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
      (gFam a g (mapOf a) (Lof a)))
    (hinl : ConLecheX86.Link.InlineOK
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size)
        (iniAt a) a g).rs.store
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size)
        (iniAt a) a g).inl.1
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size)
        (iniAt a) a g).inl.2)
    (hpacc : ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase
        (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf (mapOf a).cStrbuf))
    (hcap : ConLecheX86.F2.Compose.OuterCap.CapPureM (mapOf a) (Lof a)
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapOf a) (Wof a) a.b.size (Lof a))) :
    ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
      ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
      ((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (qAt a g).d (qAt a g).σ0 (qAt a g).g0 ∗
            ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) (qAt a g).ob (qAt a g).os) ∗
          ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
            g.ids g.hi) ∗
        anyHeap :=
  half_right_of_eqs_atM a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (mapOf a) (Lof a)
      (mapAtOf_M hok) (mapAtOf_Lw hok)
      ((ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf).d g.wi)
      (fun M => ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := M.lim2 a.b.size) (iniAt a) a g)
      (gFam a g)
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).o.ob (g.ord.map (BitVec.ofNat 32))
      (qAt a g)
      (ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a) g.ids g.hi)
      _
      (ConLecheX86.F2.Compose.FrPost.CellsTwinAt.qAt_d_lineFc a g)
      (ConLecheX86.F2.Compose.FrPost.CellsTwinAt.qAt_σ0 a g)
      (gFam_qAt a g)
      (ConLecheX86.F2.Compose.FrPost.CellsTwinAt.qAt_ob a g)
      (ConLecheX86.F2.Compose.FrPost.CellsTwinAt.qAt_os a g)
      (entails_trans
        (sepConj_mono_right
          (entails_trans (ConLecheX86.F2.Compose.FrPost.PostJ5Cap.frFJ5_entails_keeM (M := mapOf a) a rfl
            (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapOf a) (Wof a) a.b.size (Lof a)) rfl)
            (sepConj_mono_left (ConLecheX86.F2.Compose.FrPostM.keptExtraX_of (mapOf_is hok)
              (ConLecheX86.F2.Compose.FrPost.HPostD.frCall_prems a hc).1 _ _))))
        (ConLecheX86.F2.Compose.FrPost.HalfBT.cells_half_tablesT (mapOf_is hok) a
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g
          (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapOf a).lim2 a.b.size) (iniAt a) a g)
          g.p3.st (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size)
          (ConLecheX86.F2.Compose.FrPost.HPostD.frCall_prems a hc).1
          (ConLecheX86.F2.Compose.FrPost.HPostD.frCall_prems a hc).2.1
          (ConLecheX86.F2.Compose.FrPost.HPostD.frCall_prems a hc).2.2.1
          (ConLecheX86.F2.Compose.FrPost.HPostD.frCall_prems a hc).2.2.2
          hpa hpl hpst hpins hlit hsb hxs.1.symm hxs.2.symm
          (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapOf a) (Wof a) a.b.size (Lof a))
          hpure hinl hpacc hcap rfl))

end ConLecheX86.F2.Compose.FrPost.HcellsAtPrem

/-! ## The axioms of what this file adds -/
