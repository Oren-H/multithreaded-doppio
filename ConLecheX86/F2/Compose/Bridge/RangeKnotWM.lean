import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.Walk.WnC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Compose.Bridge.RangeKnotW (argsDecW RangeModel rangeModel_instList)

namespace ConLecheX86.F2.Compose.Bridge.RangeKnotWM

variable [XHost]

/-! ## KWalk's form -/

/-- KWalk's `instRevRangeK` with the reservation `dd = rsp - lo`, the entry's store `st0` and tables image `vi0`
fixed (the pre, post, ends and access facts are `instRevRangeK`'s). -/
def fixKWM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.RangeA) :=
  { instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd with
    args := fun a t => (instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

/-- **What the closed door's caller says is what the walk asks**: every value of stored range 0 is shut; the root's stored range is known or nothing stands over it. -/
theorem shutAt_of_closed {V : Tables2} {x : ConLecheX86.F2.Prove.Walk.Range.Args V} {σ : RState} {a : ConLecheX86.Prove.F7.RangeA} {t : MachineData} (hst : x.st = σ.store)
    (hvs : x.vs = a.cs) (hr : ConLecheX86.Prove.F7.RangeA.regs σ a t) (hcl : ∀ v ∈ a.cs, σ.store.lbr v.toNat = 0) (hrg : a.d = 0 ∨ σ.store.lbr a.e ≠ satLbr)
    (hle : σ.store.lbr a.e ≤ satLbr) : ConLecheX86.F2.Prove.Walk.Wn.ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat := by
  obtain ⟨hdi, -, -, hcx, -, -, -⟩ := hr
  refine ⟨fun i _ w hw => ?_, fun _ _ => ?_⟩
  · obtain ⟨v, hv, rfl⟩ : ∃ v ∈ a.cs, v.toNat = w := by
      have hm := Array.mem_of_getElem? hw
      simp only [ConLecheX86.F2.Prove.Walk.Range.Args.args, hvs, List.mem_toArray, List.mem_map] at hm
      exact hm
    simp only [lbrCut, hst, hcl v hv]
    decide
  · rw [hst, hdi, hcx]
    rcases hrg with h | h
    · exact .inl h
    · exact .inr (by omega)

/-- `rangeC` under one more clause `P` of its arguments. -/
def rangeP (V : Tables2) (dm dd : Nat) (P : ConLecheX86.F2.Prove.Walk.Range.Args V → MachineData → Prop) : Contract (ConLecheX86.F2.Prove.Walk.Range.Args V) :=
  { ConLecheX86.F2.Prove.Walk.Range.rangeC V dm dd with args := fun x t => (ConLecheX86.F2.Prove.Walk.Range.rangeC V dm dd).args x t ∧ P x t }

set_option maxHeartbeats 4000000 in
theorem fixKW_ofMP (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm nd dd : Nat} {entry : Int64} (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) (hnd : 32 ≤ nd)
    {P : ConLecheX86.F2.Prove.Walk.Range.Args (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) → MachineData → Prop}
    {Q : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.RangeA → MachineData → Prop}
    (h : (ConLecheX86.Compose.Bridge.withArea
      (rangeP (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) dm dd P) dd).Meets 0 entry)
    (hPQ : ∀ (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.RangeA) (t : MachineData) x,
      x.st = y.σ.store → x.vs = y.a.cs → ConLecheX86.Prove.F7.RangeA.regs y.σ y.a t → Q y t → P x t) :
    ({ fixKWM M L nd dd st0 vi0 g0 with args := fun y t => (fixKWM M L nd dd st0 vi0 g0).args y t ∧ Q y t } : Contract _).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨⟨h14, h15, hregs, hrep, -, -, hslack, hneed⟩, hdd, hst0, hvi0, hg0⟩, hQ⟩ := hargs
  obtain ⟨hdi, hsi, hdx, hcx, htop, hde, hda⟩ := id hregs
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
    simp only [fixKWM, instRevRangeK, rmC, ConLecheX86.Compose.Bridge.withArea, rangeP, ConLecheX86.F2.Prove.Walk.Range.rangeC,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT,
      KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.RangeA.xcells,
      ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
      show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split, hR0]
    simp only [walkCellsW]
    xentU
  ·
    have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    refine ⟨⟨⟨hso, ⟨⟨⟨⟨hwt, ?_⟩, ConLecheX86.F2.Prove.F7.EnvOKW.decls henv⟩, ?_⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hkept.2.mem, ConLecheX86.F2.Compose.Bridge.KeptTblB.TblSame.at_kept hg0⟩, hAD, hdx, ?_, ?_, ?_, hk.walkLen,
      hxi, hk.stamps, ?_, ?_, ?_, ?_⟩, hPQ y t.noMem _ rfl rfl hregs hQ⟩, ?_⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · rw [hsi]; exact htop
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
    · show RdOK (t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * y.a.cs.length)) (4 * y.a.cs.length)
      rw [hsi]; exact hxacc
  ·
    intro s
    simp only [ConLecheX86.Compose.Bridge.withArea, rangeP, ConLecheX86.F2.Prove.Walk.Range.rangeC, sepExists_sepConj_left]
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
    have hkk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    have hk1 : KeptOKW L2 y.fe img' y.x.kept { y.σ with store := st' } := hkk.1
    have hlive : ConLecheX86.Prove.F7.LiveE st' s.regs.rax.toBitVec.toNat := by
      obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hdec'
      unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2), y.x.hs⟩ :
        KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, hlive⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1.krel, hk1.t89, hk1.t11, hk1.side, hk1.leqvVals, hk1.inst, hlen', hsl', hk1.lrel, hk1.lbound, hk1.hbound,
          hk1.lbvLen, hk1.lbvFit, hk1.lbvOK, hk1.geom⟩, { hkk.2 with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hkk.2.mem htok' hts' hg0 }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after hts' hg0⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · simp only [KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.RangeA.xcells, ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT,
        ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
        show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split, hR gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2),
        ConLecheX86.F2.Compose.Bridge.KeptTblB.cells_after, ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after hts' hg0]
      simp only [walkCellsW, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT]
      xentU
    · show Red.instRevRangeF2 y.a.e y.a.args 0 y.a.cs.length y.a.d y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' })
      exact ConLecheX86.Link.Red.runW_ok.mpr ⟨st', hrun', rfl⟩
  ·
    rintro a s ⟨ha, h1, h2, h3, h4⟩
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h1, h2, h3, h4⟩

theorem instRevRangeK_of_rangeCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ st0 i0 g dd, (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd entry)
    (nd : Nat) (hnd : 32 ≤ nd) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t0 hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t0.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2
  exact fixKW_ofMP M L a.σ.store a.x.tv a.x.kept.mem hdm hnd (P := fun _ _ => True) (Q := fun _ _ => True)
    (ConLecheX86.Compose.Bridge.meets_area (fun x R ra t hcall hargs => h a.σ.store a.x.tv a.x.kept.mem (t0.regs.rsp.toBitVec.toNat - a.lo.toNat) x R ra t hcall hargs.1))
    (fun _ _ _ _ _ _ _ => trivial) a R ra t0 hcall
    ⟨⟨hargs, show t0.regs.rsp.toBitVec.toNat = a.lo.toNat + (t0.regs.rsp.toBitVec.toNat - a.lo.toNat) by omega,
      rfl, rfl, rfl⟩, trivial⟩
    hacc hstk

/-- **The same for `inst_rev_range_c`**: the closed door's contract `rangeShC` gives the closed door's knot form (`instRevRangeCK`): every value has stored range 0, and the
root's stored range is known or nothing stands over it. -/
theorem instRevRangeCK_of_rangeShCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ st0 i0 g dd, (ConLecheX86.F2.Prove.Walk.Wn.rangeShC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd entry)
    (nd : Nat) (hnd : 32 ≤ nd) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (instRevRangeCK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t0 hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hregs, hcl, hrg⟩, hrest⟩ := hargs
  have hlo : a.lo.toNat + nd ≤ t0.regs.rsp.toBitVec.toNat := hrest.2.2.2.2
  have hle : a.σ.store.lbr a.a.e ≤ satLbr := by
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hregs.2.2.2.2.2.1
    exact (lbr_spec hrest.1.1.wf hE).1
  exact fixKW_ofMP M L a.σ.store a.x.tv a.x.kept.mem hdm hnd
    (P := fun x t => ConLecheX86.F2.Prove.Walk.Wn.ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat)
    (Q := fun y _ => (∀ v ∈ y.a.cs, y.σ.store.lbr v.toNat = 0) ∧ (y.a.d = 0 ∨ y.σ.store.lbr y.a.e ≠ satLbr) ∧ y.σ.store.lbr y.a.e ≤ satLbr)
    (ConLecheX86.Compose.Bridge.meets_area (h a.σ.store a.x.tv a.x.kept.mem (t0.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    (fun y t x hst hvs hr hq => shutAt_of_closed hst hvs hr hq.1 hq.2.1 hq.2.2) a R ra t0 hcall
    ⟨⟨⟨h14, h15, hregs, hrest⟩, show t0.regs.rsp.toBitVec.toNat = a.lo.toNat + (t0.regs.rsp.toBitVec.toNat - a.lo.toNat) by omega,
      rfl, rfl, rfl⟩, hcl, hrg, hle⟩
    hacc hstk

/-! ## IotaB's forms -/

/-! ## The tie-back at the full map -/

end ConLecheX86.F2.Compose.Bridge.RangeKnotWM
