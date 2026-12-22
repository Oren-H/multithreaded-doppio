import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Supply.KnotC3
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Compose.Bridge.KeptWcore
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Compose.Placed3.Labels6
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Compose.Supply.KnotC3Kept
import ConLecheX86.Hand.Compose.Bridge.WcT2
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Compose.F7Edges.F7Edges10UnfoldDefM
import ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis
import ConLecheX86.Hand.Compose.CtCalleesXC3Dis
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.Hand.Prove.F7.ProjLazy
import ConLecheX86.F2.Compose.Bridge.KeptSeen
import ConLecheX86.Hand.Prove.Kept.XSeenText

open X86WP (XHost XInfixAt)

/-! ## `inst_rev_range_m`'s knot form over the map -/

namespace ConLecheX86.F2.Compose.Supply.KnotC3Wc.RangeMap

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.RangeKnotW (argsDecW keptRange sep17_ir sep18_ir)

variable [XHost]

def fixKWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.RangeA) :=
  { instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd with
    args := fun a t => (instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

set_option maxHeartbeats 4000000 in
theorem fixKW_ofM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) {dm nd dd : Nat}
    {entry : Int64} (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) (hnd : 32 ≤ nd)
    (h : (ConLecheX86.Compose.Bridge.withArea
      (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) dm dd) dd).Meets 0 entry) :
    (fixKWM M L nd dd st0 vi0 g0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, htop, hde, hda⟩, hrep, -, -, hslack, hneed⟩, hdd, hst0, hvi0, hg0⟩ := hargs
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, hxacc, harea⟩ := hacc
  have hk : KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hkept.1
  have hxi : (KeptW.wb y.x.kept).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 := hkept.2.wfit
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hde
  have hAD := argsDecW (st := y.σ.store) y.a.cs E hda
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRestW_irTM M y.S y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept = ((((y.S + 448#64) ↦₆₄ KeptW.irTop y.x.kept) ∗
      ((y.S + 456#64) ↦₆₄ KeptW.irK y.x.kept) ∗ ((y.S + 3840#64) ↦₆₄ KeptW.irK48 y.x.kept) ∗
        ConLecheX86.F2.Prove.Kept.MemoTable.tblCells y.S y.x.kept.mem) ∗
        (ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R)) :=
    hR (KeptW.gen y.x.kept) (KeptW.walk y.x.kept) (KeptW.irTop y.x.kept) (KeptW.irK y.x.kept)
      (KeptW.irK48 y.x.kept) y.x.kept.mem
  refine ⟨(⟨y.σ.store, y.x.img, (y.x.tv, y.x.kept.mem), (y.a.cs.map BitVec.toNat).toArray.map fun h => (y.σ.store.decodeE h).getD E,
      y.a.cs, E, KeptW.walk y.x.kept, KeptW.wb y.x.kept, KeptW.gen y.x.kept, y.lim, KeptW.irTop y.x.kept,
      KeptW.irK y.x.kept, KeptW.irK48 y.x.kept⟩, y.lo),
    wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    simp only [fixKWM, instRevRangeK, rmC, ConLecheX86.Compose.Bridge.withArea, ConLecheX86.F2.Prove.Walk.Range.rangeC,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT,
      KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.RangeA.xcells,
      ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
      show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M, hR0]
    simp only [walkCellsW]
    xentU
  ·
    have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    refine ⟨⟨hso, ⟨⟨⟨⟨hwt, ?_⟩, ConLecheX86.F2.Prove.F7.EnvOKW.decls henv⟩, ?_⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hkept.2.mem, ConLecheX86.F2.Compose.Bridge.KeptTblB.TblSame.at_kept hg0⟩, hAD, hdx, ?_, ?_, ?_, hk.walkLen,
      hxi, hk.stamps, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · rw [hsi]; exact htop
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso hde).2.2
    · rw [hdi]; exact hE
    · show 48 + dm ≤ y.lim.toNat
      omega
    · omega
    · omega
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + y.lim.toNat
      omega
    · show y.lo.toNat + dd ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ⟨hta, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hka'⟩, ?_, ?_⟩, harea⟩
    · show ConLecheX86.Prove.Store.StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
    · show RdOK (t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * y.a.cs.length)) (4 * y.a.cs.length)
      rw [hsi]; exact hxacc
  ·
    intro s
    simp only [ConLecheX86.Compose.Bridge.withArea, ConLecheX86.F2.Prove.Walk.Range.rangeC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun tp' => Entails.sepExists_elim fun kk' => Entails.sepExists_elim fun gen' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, htok', hts'⟩, _, hgr, hlen', hsl'⟩ => ?_
    have hnew' : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : wTGeom y.x.tv vi'.1 := by rw [← hvi0] at hgeo; exact hgeo
    have hrun' : instRevRangeWF2 memoNever y.σ.store y.a.e (y.a.cs.map BitVec.toNat).toArray 0 y.a.cs.length y.a.d =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hcx]; exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := instRevRangeW_specF2 hso.wf hE hAD hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hkk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    have hk1 : KeptOKW L2 y.fe img' y.x.kept { y.σ with store := st' } := hkk.1
    have hlive : ConLecheX86.Prove.F7.LiveE st' s.regs.rax.toBitVec.toNat := by
      obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hdec'
      unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2), y.x.hs⟩ :
        KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, hlive⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1.krel, hk1.t89, hk1.t11, hk1.side, hk1.leqvVals, hk1.inst, hlen', hsl', hk1.lrel, hk1.lbound,
          hk1.lbvLen, hk1.lbvFit, hk1.lbvOK, hk1.geom⟩, { hkk.2 with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hkk.2.mem htok' }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after hts' hg0⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · simp only [KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.RangeA.xcells, ConLecheX86.F2.Prove.Walk.Range.Cells,
        ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT,
        ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
        show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M,
        hR gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2),
        ConLecheX86.F2.Compose.Bridge.KeptTblB.cells_after, ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after hts' hg0]
      simp only [walkCellsW, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT]
      xentU
    · show Red.instRevRangeF2 y.a.e y.a.args 0 y.a.cs.length y.a.d y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' })
      exact ConLecheX86.Link.Red.runW_ok.mpr ⟨st', hrun', rfl⟩
  ·
    rintro a s ⟨ha, h1, h2, h3, h4⟩
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h1, h2, h3, h4⟩

theorem instRevRangeK_of_rangeCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2)
    {dm : Nat} {entry : Int64}
    (h : ∀ st0 i0 g dd, (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd entry)
    (nd : Nat) (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2
  exact fixKW_ofM M L a.σ.store a.x.tv a.x.kept.mem hdm hnd
    (ConLecheX86.Compose.Bridge.meets_area (h a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by omega,
      rfl, rfl, rfl⟩
    hacc hstk

end ConLecheX86.F2.Compose.Supply.KnotC3Wc.RangeMap

/-! ## `inst1_m`'s knot form over the map -/

namespace ConLecheX86.F2.Compose.Supply.KnotC3Wc.Inst1Map

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

variable [XHost]

/-- `L18.fixK` over the map. -/
def fixKM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd dd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      ConLecheX86.Prove.F7.HHN) :=
  { ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd with
    args := fun a t => (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t ∧
      a.S.toNat + 468 < 2 ^ 64 ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

set_option maxHeartbeats 4000000 in
theorem fixK_ofM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us)
    {dm nd dd : Nat} {entry : Int64}
    (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnd : 32 ≤ nd)
    (h : (ConLecheX86.Compose.Bridge.withArea
      (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) dm dd) dd).Meets 0 entry) :
    (fixKM M L nd dd st0 vi0 g0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hle, hlv⟩, hrep, -, -, hslack, hneed⟩, hS, hdd, hst0, hvi0, hg0⟩ := hargs
  have hdw : ConLecheX86.Prove.Store.DeclWordOK2 y.σ.store y.x.img.us := hD y.fe y.x y.σ hrep
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  have hkm : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hkept
  obtain ⟨hk, hmore⟩ := hkm
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Compose.Bridge.L18.dec_of_live hso.wf hle)
  obtain ⟨Ev, hEv⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Compose.Bridge.L18.dec_of_live hso.wf hlv)
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRestW_i1TM M y.S y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept =
      ((((y.S + 448#64) ↦₆₄ ConLecheX86.F2.Prove.View.KeptW.irTop y.x.kept) ∗
        ((y.S + 456#64) ↦₆₄ ConLecheX86.F2.Prove.View.KeptW.irK y.x.kept) ∗
        ((y.S + 464#64) ↦₃₂ ConLecheX86.F2.Prove.View.KeptW.irOne y.x.kept) ∗
        ((y.S + 3840#64) ↦₆₄ ConLecheX86.F2.Prove.View.KeptW.irK48 y.x.kept) ∗
        ConLecheX86.F2.Prove.Kept.MemoTable.tblCells y.S y.x.kept.mem) ∗
        (ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R)) :=
    hR (ConLecheX86.F2.Prove.View.KeptW.irTop y.x.kept) (ConLecheX86.F2.Prove.View.KeptW.irK y.x.kept)
      (ConLecheX86.F2.Prove.View.KeptW.irOne y.x.kept) (ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept)
      (ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept) (ConLecheX86.F2.Prove.View.KeptW.irK48 y.x.kept) y.x.kept.mem
  refine ⟨(⟨y.σ.store, y.x.img, ((y.x.tv : ConLecheX86.Prove.Store.StoreTImg), y.x.kept.mem), E,
      ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept, ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept, y.lim, ConLecheX86.F2.Prove.View.KeptW.irTop y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.irK y.x.kept, ConLecheX86.F2.Prove.View.KeptW.irOne y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.irK48 y.x.kept⟩, y.lo),
    ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
      ?_, ?_, ?_, ?_,
      fun _ _ => trivial, ?_⟩
  ·
    simp only [fixKM, ConLecheX86.F2.Prove.F7.inst1K, ConLecheX86.F2.Prove.F7.rmC,
      ConLecheX86.Compose.Bridge.withArea, ConLecheX86.F2.Prove.Walk.Inst1M.inst1C,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT,
      ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.Walk.Inst1M.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.wT, emp_sepConj]
    rw [h14', h15', ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M, hR0]
    simp only [ConLecheX86.F2.Prove.View.walkCellsW]
    xentU
  ·
    refine ⟨⟨hso, ⟨⟨⟨⟨hwt, ?_⟩, hdw⟩, ?_⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hmore.mem, ConLecheX86.F2.Compose.Bridge.KeptTblB.TblSame.at_kept hg0⟩, ?_, ?_, ?_, ?_, hk.walkLen, hmore.wfit, hk.stamps, ?_, ?_, ?_, ?_, ?_⟩,
      ?_⟩
    · show ConLecheX86.F2.Prove.View.wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso (by rw [hE]; rfl)).2.2
    · rw [hdi]; exact hE
    · rw [hsi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso (by rw [hEv]; rfl)).2.2
    · rw [hsi, hEv]; rfl
    · show 48 + dm ≤ y.lim.toNat
      omega
    · omega
    · omega
    · show t.noMem.regs.r14.toBitVec.toNat + 468 < 2 ^ 64
      rw [h14]; exact hS
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + y.lim.toNat
      omega
    · show y.lo.toNat + dd ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ⟨?_, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hka'⟩, ?_⟩, harea⟩
    · show ConLecheX86.Prove.Store.StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · first
        | exact hta
        | (rw [show t.noMem.regs.r14.toBitVec = y.S from h14]; exact hta)
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
  ·
    intro s
    simp only [ConLecheX86.Compose.Bridge.withArea, ConLecheX86.F2.Prove.Walk.Inst1M.inst1C,
      sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun tp' => Entails.sepExists_elim fun kk' => Entails.sepExists_elim fun one' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, htok', hts'⟩, _, hgr, hlen', hsl'⟩ => ?_
    have hnew' : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : ConLecheX86.F2.Prove.View.wTGeom y.x.tv vi'.1 := by rw [← hvi0] at hgeo; exact hgeo
    have hrun' : inst1WF2 y.σ.store y.a.e y.a.v y.a.d = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hsi, ← hdx]; exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := ConLecheX86.Link.inst1W_specF2 hso.wf hE hEv hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hk1 : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    obtain ⟨hk1a, hk1b⟩ := hk1
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptNewT y.x.kept tp' kk' one' gen' ws' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2), y.x.hs⟩ :
        ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨ConLecheX86.Link.Red.runW_ok.mpr ⟨st', hrun', rfl⟩,
      ⟨rfl, ConLecheX86.Compose.Bridge.L18.live_of_dec hdec'⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1a.krel, hk1a.t89, hk1a.t11, hk1a.side, hk1a.leqvVals, hk1a.inst, hlen', hsl', hk1a.lrel, hk1a.lbound,
          hk1a.lbvLen, hk1a.lbvFit, hk1a.lbvOK, hk1a.geom⟩, { hk1b with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hk1b.mem htok' }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after hts' hg0⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.Walk.Inst1M.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.wT, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT,
      ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT, emp_sepConj]
    rw [h14', h15', ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M, hR tp' kk' one' gen' ws' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2),
      ConLecheX86.F2.Compose.Bridge.KeptTblB.cells_after, ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after hts' hg0]
    simp only [ConLecheX86.F2.Prove.View.walkCellsW, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptNewT]
    xentU
  ·
    rintro a s ⟨ha, h1, h2, h3, h4⟩
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h1, h2, h3, h4⟩

theorem inst1K_of_nativeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us)
    {dm nd : Nat} {entry : Int64} (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn : ∀ st0 vi0 g dd,
      (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g) dm dd).Meets dd entry) :
    (ConLecheX86.F2.Compose.Bridge.L18.withSFit
      (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd)).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.1.2.2.2.2.2.2.2
  exact fixK_ofM M L hD a.σ.store a.x.tv a.x.kept.mem hdm hnd
    (ConLecheX86.Compose.Bridge.meets_area (hn a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    a R ra t hcall
    ⟨hargs.1, hargs.2, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by
      omega, rfl, rfl, rfl⟩ hacc hstk

theorem inst1K_of_native_plainM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat} (hM : M.Is Lb)
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us)
    {dm nd : Nat} {entry : Int64} (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn : ∀ st0 vi0 g dd,
      (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g) dm dd).Meets dd entry) :
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hka : ConLecheX86.F2.Prove.View.WholeM.keptAccW M a.S a.B a.x.kept := hacc.1.2.2.2.2
  exact inst1K_of_nativeM M L hD hnd hdm hn a R ra t hcall
    ⟨hargs, ConLecheX86.F2.Prove.ViewM.sfit_of_keptAccW hM hka⟩ hacc hstk

/-- The declaration words of every knot state at the map's whole view (the environment view's `decls`). -/
theorem declWords_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us :=
  fun _ _ _ hrep => ConLecheX86.F2.Prove.F7.EnvOKW.decls hrep.2.2.1

end ConLecheX86.F2.Compose.Supply.KnotC3Wc.Inst1Map

/-! ## The bundle -/

namespace ConLecheX86.F2.Compose.Supply.KnotC3Wc

open ConLecheX86.Compose (HostOf)

abbrev RO : Program := ConLecheX86.Text.Version9.rodata

/-- The room every callee of the five this file chooses gets. -/
theorem room_ok : 65536 + 128 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  unfold ConLecheX86.Prove.F7.cStackSlack; omega

/-- **`whnf_core`'s callee bundle `WhnfCore.Hyp` at every map and views**, relative only to the `reduce_proj` and
`iota_rec` arms (`hrp`, `hir`); `proj_lazy`'s field is paid from `hrp` and the bundle's own callees. -/
theorem whnfCoreHyp_c3 [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (hrp : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.ReduceProjAt M V)
    (hir : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.IotaRecAt M V)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    KnotC3.WhnfCoreHypAt M V := by
  obtain ⟨nr, hnr, hrpM⟩ := hrp M hM V
  obtain ⟨ni, hni, hirM⟩ := hir M hM V
  obtain ⟨_, p_wg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_wcore_get
  obtain ⟨_, p_wp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_wcore_put
  obtain ⟨_, p_ma⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_prj⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ww⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_ir⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, p_sl⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_len
  obtain ⟨_, p_sf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_fill
  obtain ⟨_, p_rp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_reduce_proj
  obtain ⟨_, p_xg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  obtain ⟨_, p_cv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_val_at
  obtain ⟨_, p_xs⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_seen
  obtain ⟨_, p_xp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, p_kf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p_rw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  have h_irr : (ConLecheX86.F2.Prove.F7.instRevRangeK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) 65536).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") :=
    RangeMap.instRevRangeK_of_rangeCM M V.WL
      (fun st0 i0 dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk p_ir p_app p_lam p_pi p_bv p_let p_prj
        p_ww i0 st0 dd)
      65536 (by omega) ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack
  have h_sl := ConLecheX86.F2.Prove.F5.Spine.spine_len_meets p_sl
  have h_sf := ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets p_sf
  have h_ef := ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef
  have h_xg : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (fun fe e => ConLecheX86.Model.probeU fe e .whnf) 0).Meets 0 (Kraken.Labels.label! "kr_x_get") :=
    ConLecheX86.F2.Compose.F7Edges10.whnf_getC_of_xGetK
      (ConLecheX86.F2.Compose.Bridge.Kept.xGetK_meets p_xg ConLecheX86.F2.Compose.Supply.KnotC3Kept.lmGet_c3
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) 0)
  have h_xs : (ConLecheX86.Hand.Prove.F7.ProjLazy.seenC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 0).Meets 0
      (Kraken.Labels.label! "kr_x_seen") :=
    ConLecheX86.F2.Compose.Bridge.Kept.seenK_of_meets (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
      (ConLecheX86.Hand.Prove.Kept.XSeen.kr_x_seen_meets_text p_xs)
  have h_pw : (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (fun fe e => ConLecheX86.Model.putUMF2 V.L2 fe e .whnf) 48).Meets 0 (Kraken.Labels.label! "kr_x_put") :=
    ConLecheX86.F2.Compose.F7Edges10.whnf_putC_of_xPutK
      (ConLecheX86.F2.Compose.Bridge.Kept.xPutK_meets p_xp p_kf p_rw ConLecheX86.F2.Compose.Supply.KnotC3Kept.lmPut48_c3
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL) (Nat.le_refl 48))
  have h_cv : (ConLecheX86.F2.Prove.F5c.constValAtK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0
      (Kraken.Labels.label! "const_val_at") :=
    ConLecheX86.F2.Compose.F7Edges10.constValAtK_of_allF5M (ro := RO)
      (ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis.allF5_of_c3_holds RO V) M
      (fun i0 => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V i0) p_cv
  refine ⟨{ ng := 65536, np := 65536, nm := 65536, nr := nr, ni := ni, nrr := 65536, n1 := 65536 }, ?_⟩
  exact
    { get := ConLecheX86.F2.Compose.Bridge.Kept.wgetK_of_meets
        (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) (ng := 65536) (by omega)
        (ConLecheX86.F2.Compose.F8.f8_kr_wcore_get (ro := RO) ConLecheX86.F2.Compose.F8.kr_x_get_in3
          ConLecheX86.F2.Compose.F8.lm_get_in3 p_wg)
      put := ConLecheX86.F2.Compose.Bridge.Kept.wputK_of_meets
        (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWithEnvM M V.WL) (np := 65536) (by omega)
        (ConLecheX86.F2.Compose.F8.f8_kr_wcore_put (ro := RO) ConLecheX86.F2.Compose.F8.res_walk_in3
          ConLecheX86.F2.Compose.F8.kr_fresh_in3 ConLecheX86.F2.Compose.F8.kr_x_put_in3
          ConLecheX86.F2.Compose.F8.lm_put_in3 p_wp)
      mkn := ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNK_of_native p_ma
        (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nm := 65536) (dg := 0)
        ConLecheX86.Prove.Store.storeT2_keep (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_app)
        (by omega) (by omega)
      rp := hrpM
      ir := hirM
      irr := h_irr
      i1 := Inst1Map.inst1K_of_native_plainM hM V.WL (Inst1Map.declWords_wholeM M V.WL) (nd := 65536) (by omega)
        ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack
        (fun st0 vi0 dd => ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk p_ir p_app p_lam p_pi p_bv p_let p_prj
          p_ww vi0 st0 dd)
      sl := h_sl
      sf := h_sf
      ef := h_ef
      hng := room_ok
      hnp := room_ok
      hnm := room_ok
      hnr := hnr
      hni := hni
      hnrr := room_ok
      hn1 := room_ok
      hKC := ConLecheX86.F2.Prove.F7.KnotWc.m3_wc_slot V.L2
      pl := fun f hb => ConLecheX86.Hand.Prove.F7.ProjLazy.proj_lazy_meets
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) V.L2 p_rp 0 f
        (by unfold ConLecheX86.Prove.F7.cStackSlack; omega) hnr room_ok
        (by unfold ConLecheX86.Prove.F7.cStackSlack; omega) (by unfold ConLecheX86.Prove.F7.cStackSlack; omega)
        (ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM.rnView_of_whole M V.WL)
        h_sl h_ef h_xg h_xs h_pw h_cv (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL) (hrpM f hb) h_sf h_irr
      t2 := ConLecheX86.F2.Compose.Bridge.Kept.wcT2_of (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) }

/-- The theorem's type is the abbreviation's at every map (checked by the elaborator). -/
example [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (hrp : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.ReduceProjAt M V)
    (hir : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.IotaRecAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.WhnfCoreHypAt M V :=
  fun M _ hM V => whnfCoreHyp_c3 hrp hir M hM V

end ConLecheX86.F2.Compose.Supply.KnotC3Wc
