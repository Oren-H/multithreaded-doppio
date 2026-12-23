import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F7.M2c.CallWscoped
import ConLecheX86.F2.Prove.Store.BvarLimit
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.Compose.Bridge.RefinePost
import ConLecheX86.Compose.Bridge.WscopedKnot
import ConLecheX86.Hand.Compose.WscKept

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws KeptW KeptOKW)
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg rmC KCells)
open ConLecheX86.Prove.F7 (KnotWords LimitCell FuelCell TowerCell fuelTop cStackSlack)

namespace ConLecheX86.F2.Compose.Bridge.WscopedKnotM

open ConLecheX86.Compose.Bridge.WscopedKnot (WsK wsSig wscopedH wscopedH_run)
open ConLecheX86.Hand.Compose.WscKept (keptT keptRestT irTailW_split irTailT_keptT wsc_keptT at_wsc keptOK_T memSame_T
  ok_wsc acc_wsc)

variable [XHost]

/-! ## The contract at the map's view -/

def wscopedKM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) WsK) :=
  rmC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) wsSig (fun x _ _ => wscopedH x.d x.e) fuelTop

/-! ## The bridge -/

set_option maxHeartbeats 4000000 in
theorem wscopedKM_of_wscoped2C (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {entry : Int64}
    (h : ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C.Meets 0 entry) : (wscopedKM M L).Meets 0 entry := by
  refine ConLecheX86.Compose.Bridge.Contract.Meets.refine_post h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hde⟩, hrep, -, -, hslack, hneed⟩ := hargs
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, -, harea⟩ := hacc
  have hk : KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hkept.1
  have hxi : (KeptW.wb y.x.kept).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 := hkept.2.wfit
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  have hcs : cStackSlack = 1048576 := rfl
  have hf : ConLecheX86.Hand.Kept.FrWsc.OK y.fe y.σ y.x.kept.mem.fr.wsc := ok_wsc (M := M) (L2 := L2) hkept
  have hfa : ConLecheX86.Hand.Kept.FrWsc.Acc y.S y.x.kept.mem.fr.wsc := acc_wsc hka'
  refine ⟨⟨y.σ.store, y.x.img, y.lim, y.lo, KeptW.gen y.x.kept, KeptW.wb y.x.kept, KeptW.walk y.x.kept,
      y.x.kept.mem.fr.wsc.ws⟩,
    ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 y.x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 y.x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.x.img.limit - 3)) ∗
      HotCellsApp2 y.S y.x.img.tapp ∗
      HotCellsLam2 y.S y.x.img.tlam ∗
      HotCellsPi2 y.S y.x.img.tpi ∗
      ConLecheX86.F2.Prove.View.wT.cells y.S y.x.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      keptRestT M y.S y.x.kept ∗ FuelCell y.S y.φ ∗ TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ hx => hx⟩
  ·
    simp only [wscopedKM, rmC, wsSig, KCells, KnotWords, LimitCell, StoreCells2,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
      ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C, ConLecheX86.F2.Prove.F5.Wscoped2.WsCells,
      ConLecheX86.F2.Prove.F5.Wscoped2.WscCells, keptRestT, irTailW_split, ConLecheX86.Hand.Kept.FrWsc.cells,
      at_wsc, ConLecheX86.Prove.Walk.LiftCells, emp_sepConj]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    xentU
  ·
    have hneed' : y.lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    refine ⟨hso, ?_, hneed', ?_, hk.walkLen, hxi, hk.stamps, hf.1, hf.2⟩
    · show y.lo.toNat + 64 ≤ y.lim.toNat
      omega
    · rw [hsi]; exact hde
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, harea, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact RdOK.of_wr hsa.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hsa.1.sub 56 8 (by decide))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hsa.1.sub 532 4 (by decide)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hsa.1.sub 928 8 (by decide))
    · have hw : WrOK (KeptW.wb y.x.kept) (8 * (KeptW.walk y.x.kept).length) := by
        first | exact hka'.2.2.2.2.2.1 | exact hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      exact hw
    · show WrOK (t.noMem.regs.r14.toBitVec + 37748736#64) (8 * ConLecheX86.F2.Prove.F5.Wscoped2.wscWords)
      rw [h14]
      have hw := hfa.1
      rw [hf.1] at hw
      exact hw
  ·
    rintro s ⟨b, hb, hrax⟩
    have hb' : wscopedBW y.σ.store y.a.d y.a.e = some b := by
      rw [← hdi, ← hsi]; exact hb
    have E : ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C.post
        ⟨y.σ.store, y.x.img, y.lim, y.lo, KeptW.gen y.x.kept, KeptW.wb y.x.kept, KeptW.walk y.x.kept,
      y.x.kept.mem.fr.wsc.ws⟩ t.noMem s ∗
        (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 y.x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 y.x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.x.img.limit - 3)) ∗
          HotCellsApp2 y.S y.x.img.tapp ∗
          HotCellsLam2 y.S y.x.img.tlam ∗
          HotCellsPi2 y.S y.x.img.tpi ∗
          ConLecheX86.F2.Prove.View.wT.cells y.S y.x.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
          ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          keptRestT M y.S y.x.kept ∗ FuelCell y.S y.φ ∗ TowerCell y.S y.e) ⊢
            (wscopedKM M L).post y t.noMem s := by
      simp only [ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C, sepExists_sepConj_left]
      refine Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' =>
        Entails.sepExists_elim fun wsc' => ?_
      simp only [sepConj_assoc]
      refine Entails.pure_left fun ⟨hlen', hsl', hwl', hwok'⟩ => ?_
      refine Entails.sepExists_right b (Entails.sepExists_right y.σ
        (Entails.sepExists_right (⟨y.x.img, y.x.tv, y.x.env, keptT y.x.kept gen' ws' ⟨wsc'⟩, y.x.hs⟩ :
          KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
      refine entails_trans ?_ (pure_intro ⟨wscopedH_run hb', hrax,
        ⟨hso, hwt, henv, hh, keptOK_T (M := M) (g := gen') (ws := ws') (f := ⟨wsc'⟩) hkept hlen' hsl' ⟨hwl', hwok'⟩⟩,
        ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, memSame_T (k := y.x.kept) (g := gen') (ws := ws') (f := ⟨wsc'⟩) (hf.1.trans hwl'.symm)⟩⟩,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
      simp only [KCells, KnotWords, LimitCell, StoreCells2, wsSig,
        ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
        ConLecheX86.F2.Prove.View.KeptW.lbvI,
        ConLecheX86.F2.Prove.F5.Wscoped2.WsCells, ConLecheX86.Prove.Walk.LiftCells,
        ConLecheX86.F2.Prove.F5.Wscoped2.WscCells, keptRestT, irTailW_split, irTailT_keptT, wsc_keptT,
        ConLecheX86.Hand.Kept.FrWsc.cells, at_wsc, emp_sepConj]
      try simp only [keptT]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
      xentU
    exact fun hp hq => ⟨E hp hq, trivial⟩

/-! ## The callers' forms at the map's view -/

theorem wsK_wholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {f : Int64}
    (hws : ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C.Meets 0 f) :
    (ConLecheX86.F2.Prove.F7.M2c.CallWscoped.wsK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))).Meets 0 f :=
  wscopedKM_of_wscoped2C M L hws

/-! ## The walk's bvar bound at the map's view -/

theorem bvarBound65536_wholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ∀ {st : Store} {img : StoreImg2} {tv : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.Img},
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.ok st img tv → st.WF2 →
        ∀ {h : Handle} {E : ConLeche.Expr}, st.decodeE h = some E → E.bvarBound ≤ 65536 :=
  fun hok hwf2 _ _ hd => ConLecheX86.Prove.Store.storeT2_decode_bvarBound hwf2.toWF hok hd

end ConLecheX86.F2.Compose.Bridge.WscopedKnotM
