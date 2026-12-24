import ConLecheX86.F2.Compose.Bridge.InstListIKnot
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.InstListIKnotM
open ConLecheX86.F2.Compose.Bridge.InstListIKnot (cellsOf cellsOf_length cellsOf_toNat)

variable [XHost]

/-! ## The form at one reservation -/

/-- `instListI` at the view over the map, with the reservation `dd = rsp - lo`, the entry's store `st0` and tables
image `vi0` fixed. -/
def fixLWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd dd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      ConLecheX86.F2.Prove.F7.Infer.GuardSig.IL) :=
  { ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd with
    args := fun a t =>
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

set_option maxHeartbeats 4000000 in
theorem fixLW_ofM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) {dm nd dd : Nat} {entry : Int64} (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) (hnd : 32 ≤ nd)
    (h : (ConLecheX86.Compose.Bridge.withArea
      (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) dm dd) dd).Meets 0 entry) :
    (fixLWM M L nd dd st0 vi0 g0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hle, hlv, htop⟩, hrep, -, -, hslack, hneed⟩, hdd, hst0, hvi0, hg0⟩ := hargs
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, hxacc, harea⟩ := hacc
  have hk : KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hkept.1
  have hxi : (KeptW.wb y.x.kept).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 := hkept.2.wfit
  have hde : (y.σ.store.decodeE y.a.e).isSome := ConLecheX86.Compose.Bridge.InstListIKnot.dec_of_live hso.wf hle
  have hlt : ∀ v ∈ y.a.vs, v < 2 ^ 32 := fun v hv =>
    (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso
      (ConLecheX86.Compose.Bridge.InstListIKnot.dec_of_live hso.wf (hlv v hv))).2.2
  have hcn : (cellsOf y.a).map BitVec.toNat = y.a.vs.reverse := cellsOf_toNat y.a hlt
  have hcl : (cellsOf y.a).length = y.a.vs.length := cellsOf_length y.a
  have hda : ∀ v ∈ cellsOf y.a, (y.σ.store.decodeE v.toNat).isSome := by
    intro v hv
    have hv' : v.toNat ∈ (cellsOf y.a).map BitVec.toNat := List.mem_map.mpr ⟨v, hv, rfl⟩
    rw [hcn] at hv'
    exact ConLecheX86.Compose.Bridge.InstListIKnot.dec_of_live hso.wf (hlv _ (List.mem_reverse.mp hv'))
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hde
  have hAD := ConLecheX86.F2.Compose.Bridge.RangeKnotW.argsDecW (st := y.σ.store) (cellsOf y.a) E hda
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRestW_irTM M y.S y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept = ((((y.S + 448#64) ↦₆₄ KeptW.irTop y.x.kept) ∗
      ((y.S + 456#64) ↦₆₄ KeptW.irK y.x.kept) ∗ ((y.S + 3840#64) ↦₆₄ KeptW.irK48 y.x.kept) ∗
        ConLecheX86.F2.Prove.Kept.MemoTable.tblCells y.S y.x.kept.mem) ∗
        (ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R)) :=
    hR (KeptW.gen y.x.kept) (KeptW.walk y.x.kept) (KeptW.irTop y.x.kept) (KeptW.irK y.x.kept)
      (KeptW.irK48 y.x.kept) y.x.kept.mem
  refine ⟨(⟨y.σ.store, y.x.img, (y.x.tv, y.x.kept.mem),
      ((cellsOf y.a).map BitVec.toNat).toArray.map fun h => (y.σ.store.decodeE h).getD E,
      cellsOf y.a, E, KeptW.walk y.x.kept, KeptW.wb y.x.kept, KeptW.gen y.x.kept, y.lim, KeptW.irTop y.x.kept,
      KeptW.irK y.x.kept, KeptW.irK48 y.x.kept⟩, y.lo),
    wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    simp only [fixLWM, ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI, rmC,
      ConLecheX86.F2.Prove.F7.Infer.GuardSig.IL.cells, ConLecheX86.Compose.Bridge.withArea,
      ConLecheX86.F2.Prove.Walk.Range.rangeC,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT,
      KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT, ConLecheX86.Compose.Bridge.InstListIKnot.words32_eq,
      cellsOf, List.length_map, List.length_reverse]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
      show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M, hR0]
    simp only [walkCellsW]
    xentU
  ·
    have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    refine ⟨⟨hso, ⟨⟨⟨⟨hwt, ?_⟩, ConLecheX86.F2.Prove.F7.EnvOKW.decls henv⟩, ?_⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hkept.2.mem, ConLecheX86.F2.Compose.Bridge.KeptTblB.TblSame.at_kept hg0⟩, hAD, ?_, ?_, ?_, ?_, hk.walkLen,
      hxi, hk.stamps, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · exact (show t.regs.rdx.toBitVec.toNat = (cellsOf y.a).length by rw [hcl]; exact hdx)
    · rw [hsi]
      exact (show 4 * (cellsOf y.a).length ≤ y.a.top.toNat by rw [hcl]; exact htop)
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso hde).2.2
    · rw [hdi]; exact hE
    · show 4816 + dm ≤ y.lim.toNat
      omega
    · omega
    · omega
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 4816 + dm ≤ dd + y.lim.toNat
      omega
    · show y.lo.toNat + dd ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ⟨hta, by
      show ConLecheX86.F2.Prove.Kept.MemoTable.TblAcc t.noMem.regs.r14.toBitVec _
      rw [h14]; exact ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hka'⟩, ?_, ?_⟩, harea⟩
    · show ConLecheX86.Prove.Store.StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
    · show RdOK (t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * (cellsOf y.a).length)) (4 * (cellsOf y.a).length)
      rw [hsi, hcl]; exact hxacc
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
    have hrun' : instRevRangeWF2 memoNever y.σ.store y.a.e ((cellsOf y.a).map BitVec.toNat).toArray 0
        (cellsOf y.a).length y.a.d = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hcx]; exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := instRevRangeW_specF2 hso.wf hE hAD hrun'
    have hm : instListHF2 y.a.e y.a.vs y.a.d y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) := by
      have h0 := ConLecheX86.F2.Compose.Bridge.RangeKnotW.instListH_runW hso.wf hAD hrun'
      have hr : (ConLecheX86.Prove.F7.IotaB.hs (cellsOf y.a)).reverse = y.a.vs := by
        simp only [ConLecheX86.Prove.F7.IotaB.hs]; rw [hcn, List.reverse_reverse]
      rwa [hr] at h0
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
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env,
        ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2), y.x.hs⟩ :
        KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨hm, ⟨rfl, hlive⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1.krel, hk1.t89, hk1.t11, hk1.side, hk1.leqvVals, hk1.inst, hlen', hsl', hk1.lrel, hk1.lbound, hk1.hbound,
          hk1.lbvLen, hk1.lbvFit, hk1.lbvOK, hk1.geom⟩, { hkk.2 with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hkk.2.mem htok' hts' hg0 }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after hts' hg0⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    simp only [KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI, ConLecheX86.F2.Prove.F7.Infer.GuardSig.IL.cells,
      ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT,
      ConLecheX86.Compose.Bridge.InstListIKnot.words32_eq, cellsOf, List.length_map, List.length_reverse]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
      show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M, hR gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2),
        ConLecheX86.F2.Compose.Bridge.KeptTblB.cells_after, ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after hts' hg0]
    simp only [walkCellsW, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT]
    xentU
  ·
    rintro a s ⟨ha, h1, h2, h3, h4⟩
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h1, h2, h3, h4⟩

/-! ## The bridge -/

theorem instListI_of_rangeCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ st0 i0 g dd, (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd entry)
    (nd : Nat) (hnd : 32 ≤ nd) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2
  exact fixLW_ofM M L a.σ.store a.x.tv a.x.kept.mem hdm hnd
    (ConLecheX86.Compose.Bridge.meets_area (h a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by omega,
      rfl, rfl, rfl⟩
    hacc hstk

/-! ## The tie-back at the full map -/

end ConLecheX86.F2.Compose.Bridge.InstListIKnotM
