import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.Hand.KeptTblEntry
import ConLecheX86.F2.Compose.FrPost.PureTopJ5
import ConLecheX86.F2.Compose.FrPost.PureTopJ5Geom
import ConLecheX86.F2.Compose.FrPost.TableRunJ5
import ConLecheX86.F2.Prove.F9.ClEnvGeomM
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.InitWholeM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F0.LayoutMap (initAt)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)

namespace ConLecheX86.F2.Compose.FrPost.PureTopJ5Call

variable [XHost]

/-- **`hWr` from the call**: the writable work region from `W'` on, of length `Lof a`. -/
theorem wrOK_call {code ro} {k0 k1 : Nat} {a : CallArgs}
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a) : WrOK (Wof a) (Lof a) := by
  have hok : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ a.wlen - (padOf a.work).toNat := hc.1
  have h0 : 0 < ConLecheX86.F2.Model.Layout.W_SMALL_MIN := by decide
  exact ConLecheX86.Prove.F9.ClCheck.wr_from a.work hc.2.2.2.2.2.2.2.1.2.2.2.1 (by omega)

theorem pureW_topJ5_call {code ro} {k0 k1 : Nat}
    {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} {a : CallArgs}
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a)
    (hR : ConLecheX86.F2.Prove.ViewM.KeptOKWEntryM (mapOf a))
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St ((mapOf a).lim2 a.b.size)) (pins : BitVec 64)
    (cg : ConLecheX86.Compose.OuterCap.CapG)
    (hrs : σ.rs = initAt (mapOf a) g.p3.st a.b.size)
    (hfv : ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ = ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty
      (ConLecheX86.F2.Compose.FrPost.wkTopC (mapOf a).arenaLimit).names)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hmg : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) a.b.size))
    (hmi : ConLecheX86.F2.Prove.Kept.MemoTable.TblAcc (Wof a) (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) a.b.size)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (ConLecheX86.F2.Compose.FrPostM.OFM (mapOf a) (Lof a)) (mapOf a)
      (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ
      (ConLecheX86.F2.Compose.FrPostM.g0OfM (mapOf a) (Lof a) (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2 g.hs
        g.wi pins (lZ (mapOf a) a) (liZ (mapOf a) a) (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) a.b.size) cg) := by
  have hM := mapOf_is hc.1
  have hW : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64 :=
    ConLecheX86.F2.Prove.F9.ClEnvGeomM.wEnd_of_call hc.2.1 hc.1 hc.2.2.2.2.1
  have hal : (Wof a).toNat % 8 = 0 := ConLecheX86.Prove.F9.FrPreLCells.wal_of_call a hc.2.2.2.2.1 hc.2.1
  have hWr := ConLecheX86.F2.Compose.FrPost.PureTopJ5Call.wrOK_call hc
  obtain ⟨hgr, hh, hwk, hbl0⟩ := ConLecheX86.F2.Compose.FrPost.TableRunJ5.tableRun_J5 hc.1 g hg
  have hfr : 276824064 + 58720256 ≤ (mapOf a).endB :=
    hM.ok.inside (276824064, 58720256)
      (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas,
        List.mem_append, List.mem_cons, true_or, or_true])
  have hllq : ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ + ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES ≤ (mapOf a).endB :=
    hM.ok.inside (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES)
      (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas,
        List.mem_append, List.mem_cons, true_or, or_true])
  have hle : (mapOf a).endB ≤ Lof a := hM.ok.endB_le
  have hce : ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END = 536870912 := rfl
  have hllq' : 536870912 ≤ (mapOf a).endB := hllq
  have hfrW : WrOK (Wof a) ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by
    have h := WrOK.sub hWr 0 ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END (show 0 + ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END ≤ Lof a by omega)
    simpa using h
  have hfrB : (Wof a).toNat + ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END ≤ 2 ^ 64 := by omega
  have hpwm : (mapOf a).pwm + ConLecheX86.Hand.Kept.FrPwm.C_PWM_BYTES < (mapOf a).endB := hM.pwm_lt_endB
  have hpw8 : (mapOf a).pwm % 8 = 0 := hM.pwm_mod8
  have hpwW : WrOK (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).pwm) ConLecheX86.Hand.Kept.FrPwm.C_PWM_BYTES :=
    WrOK.sub hWr (mapOf a).pwm _ (by omega)
  have hpwA : (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).pwm).toNat % 8 = 0 := by
    rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) (mapOf a).pwm (by omega)]
    omega
  have hask : (mapOf a).ask + 33554432 < (mapOf a).endB := hM.ask_lt_endB
  have has64 : (mapOf a).ask % 64 = 0 := hM.ask_mod64
  have hasW : WrOK (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).ask) 33554432 := WrOK.sub hWr (mapOf a).ask _ (by omega)
  have hasA : (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).ask).toNat % 8 = 0 := by
    rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) (mapOf a).ask (by omega)]
    omega
  have hho : (mapOf a).pair2 + ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES < (mapOf a).endB := hM.pair2_lt_endB
  have hhoW : WrOK (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).pair2) (8 * ConLecheX86.Hand.Kept.FrHome.HOME_WORDS) := by
    rw [← ConLecheX86.Hand.Kept.FrHome.home_bytes]
    exact WrOK.sub hWr (mapOf a).pair2 _ (by omega)
  have hxin : (mapOf a).xstk + (mapOf a).cXstk ≤ (mapOf a).endB :=
    hM.ok.inside ((mapOf a).xstk, (mapOf a).cXstk)
      (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas,
        List.mem_append, List.mem_cons, true_or, or_true])
  have hxsz : (ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk)).toNat -
      (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk).toNat = (mapOf a).cXstk :=
    ConLecheX86.F2.Prove.F9.FrPreLCellsM.xstk_size hM (Wof a) hW
  have hxc : 0 < (mapOf a).cXstk := by
    rcases hM with ⟨h, -⟩ | ⟨h, -, -⟩ <;> rw [h]
    · show 0 < ConLecheX86.F2.Model.Layout.C_XSTK; decide
    · show 0 < ConLecheX86.F2.Model.Layout.C_XSTK_SM; decide
  have hxle : (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk).toNat ≤
      (ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk)).toNat := by omega
  have hxw : WrOK (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk)
      ((ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk)).toNat -
        (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk).toNat) := by
    rw [hxsz]; exact WrOK.sub hWr (mapOf a).xstk _ (by omega)
  have hxlow : ConLecheX86.Hand.Kept.FrXs.LOW ≤ (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk).toNat := by
    have h1 : ConLecheX86.Hand.Kept.FrXs.LOW ≤ (mapOf a).xstk := by
      rcases hM with ⟨h, -⟩ | ⟨h, -, -⟩ <;> rw [h]
      · show ConLecheX86.Hand.Kept.FrXs.LOW ≤ ConLecheX86.F2.Model.Layout.W_XSTK; decide
      · show ConLecheX86.Hand.Kept.FrXs.LOW ≤ ConLecheX86.F2.Model.Layout.W_XSTK_SM; decide
    rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) (mapOf a).xstk (by omega)]
    omega
  have hx8 : (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk).toNat % 8 = 0 := by
    have h1 : (mapOf a).xstk % 8 = 0 := by
      rcases hM with ⟨h, -⟩ | ⟨h, -, -⟩ <;> rw [h]
      · show ConLecheX86.F2.Model.Layout.W_XSTK % 8 = 0; decide
      · show ConLecheX86.F2.Model.Layout.W_XSTK_SM % 8 = 0; decide
    rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) (mapOf a).xstk (by omega)]
    omega
  have hxend : (ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk)).toNat + 134217728 ≤ 2 ^ 64 := by
    have h1 : (mapOf a).xstk + (mapOf a).cXstk + 134217728 ≤ (mapOf a).endB := by
      have h0 := hM.small_le_endB
      rcases hM with ⟨h, -⟩ | ⟨h, -, -⟩
      · rw [h]; decide
      · refine Nat.le_trans ?_ h0
        rw [h]; show ConLecheX86.F2.Model.Layout.W_XSTK_SM + ConLecheX86.F2.Model.Layout.C_XSTK_SM + 134217728 ≤ _; decide
    rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) ((mapOf a).xstk + (mapOf a).cXstk) (by omega)]
    omega
  exact ConLecheX86.F2.Compose.FrPost.PureTopJ5.pureW_topJ5_lim2 hM hR a (xgJ5 a) g σ _ pins cg
    (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) a.b.size) hrs hfv hg
    hgr hh hwk hbl0 (ConLecheX86.F2.Compose.FrPost.TableRunJ5.hzE_J5 a hW hal)
    (ConLecheX86.F2.Compose.FrPost.TableRunJ5.hfuel_J5 a) rfl hW hal hWr
    (ConLecheX86.F2.Compose.FrPost.PureTopJ5.geomJ5_of hM a g.p3.st hW hal hWr)
    (by simp [ConLecheX86.Hand.KeptTblEntry.tblEntry]) (by simp [ConLecheX86.Hand.KeptTblEntry.tblEntry]) rfl hmg rfl
    ⟨hmi, ConLecheX86.F2.Prove.Kept.MemoTable.FrAcc.entry hfrW hfrB hal hpwW hpwA hxle hxw hxlow hx8 hxend hasW hasA hhoW⟩

end ConLecheX86.F2.Compose.FrPost.PureTopJ5Call
