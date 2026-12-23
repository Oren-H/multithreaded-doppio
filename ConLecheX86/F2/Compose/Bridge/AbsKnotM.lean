import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Link ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Compose.Bridge.AbsKnotM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

omit [XHost] in
theorem keptOK_walkAM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : ConLecheX86.Model.Lim2} {fe : EnvV}
    {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) {g : BitVec 32} {ws : List (BitVec 64)}
    (hl : ws.length = ConLecheX86.Prove.Walk.aWords)
    (hs : ConLecheX86.Prove.Walk.StampsLe g ws) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA k g ws) σ :=
  ⟨⟨h.1.krel, h.1.t89, h.1.t11, h.1.side, h.1.leqvVals, h.1.inst, hl, hs, h.1.lrel, h.1.lbound, h.1.lbvLen,
    h.1.lbvFit, h.1.lbvOK, h.1.geom⟩, { h.2 with }⟩

/-! ## `abs1` over the map -/

/-- The knot form at one reservation `dd` (the grant is `dd + 32`), the entry's store `st0` and tables image
`vi0`, at the whole view over the map `M`. -/
def fix1M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd dd : Nat) (st0 : Store) (vi0 : StoreTImg) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.HD) :=
  { ConLecheX86.F2.Prove.F7.Infer.abs1I (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd with
    args := fun a t => (ConLecheX86.F2.Prove.F7.Infer.abs1I (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + (dd + 32) ∧ a.σ.store = st0 ∧ a.x.tv = vi0 }

set_option maxHeartbeats 4000000 in
/-- **The bridge at one reservation `dd`, over the map** (one `Contract.Meets.refine`; `AbsKnot.fix1_of`'s
proof with the kept cells, the kept frame and the kept step taken at the map). -/
theorem fix1_ofM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {dm nd dd : Nat} {entry : Int64} (st0 : Store) (vi0 : StoreTImg)
    (hdm : 48 + dm ≤ cStackSlack)
    (h : (withArea (ConLecheX86.F2.Prove.Walk.walkAbs1C (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) dm dd) (dd + 32)).Meets 0 entry) :
    (fix1M M L nd dd st0 vi0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hle⟩, hrep, -, -, hslack, -⟩, hsp, hst0, hvi0⟩ := hargs
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  have hDw : DeclWordOK2 y.σ.store y.x.img.us := (show ConLecheX86.F2.Prove.F7.EnvOKW y.fe y.σ.store y.x.img y.x.env from henv).decls
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  have hkm : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hkept
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Compose.Bridge.AbsKnot.decode_of_liveA hso.wf hle)
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  refine ⟨(⟨y.σ.store, y.x.img, (y.x.tv : StoreTImg), ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept, ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept, y.lim⟩, y.lo),
    ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    simp only [fix1M, ConLecheX86.F2.Prove.F7.Infer.abs1I, ConLecheX86.F2.Prove.F7.rmC, withArea, ConLecheX86.F2.Prove.Walk.walkAbs1C,
      ConLecheX86.Prove.Walk.LiftCells, ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.F7.KCells, KnotWords, LimitCell, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Prove.View.wT, emp_sepConj]
    rw [h14', h15']
    xentU
  ·
    refine ⟨⟨hso, ⟨⟨⟨hwt, ?_⟩, hDw⟩, ?_⟩, ?_, ?_, hkm.1.walkLen, hkm.2.wfit, hkm.1.stamps, ?_, ?_, ?_⟩, ?_⟩
    · show ConLecheX86.F2.Prove.View.wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso (by rw [hE]; rfl)).2.2
    · rw [hdi, hE]; rfl
    · show 48 + dm ≤ y.lim.toNat
      omega
    · show 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      have : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + (dd + 32) := hsp
      omega
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 16 + dm ≤ dd + y.lim.toNat
      have : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + (dd + 32) := hsp
      omega
    · show y.lo.toNat + (dd + 32) ≤ t.noMem.regs.rsp.toBitVec.toNat
      have : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + (dd + 32) := hsp
      omega
  ·
    refine ⟨⟨?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := hka'.2.2.2.2.2.1
      rw [hkm.1.walkLen] at hw
      exact hw
  ·
    intro s
    simp only [withArea, ConLecheX86.F2.Prove.Walk.walkAbs1C, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, _, hgr, hlen', hsl', _⟩ => ?_
    have hnew' : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : ConLecheX86.F2.Prove.View.wTGeom y.x.tv vi' := by rw [← hvi0] at hgeo; exact hgeo
    have hrun' : ConLecheX86.Model.abs1WF2 memoAlways y.σ.store y.a.i y.a.d 0 = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hsi, ← hdx]; exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := ConLecheX86.Link.abs1W_specF2 hso.wf hE hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' := ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
      (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hk1 : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi', y.x.env, ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA y.x.kept gen' ws', y.x.hs⟩ :
        ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨ConLecheX86.Compose.Bridge.AbsKnot.runW_ofA hrun', ⟨rfl, ConLecheX86.Compose.Bridge.AbsKnot.live_of_decodeA (by rw [hdec']; rfl)⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext, keptOK_walkAM hk1 hlen' hsl'⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hkm.1.walkLen.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, LimitCell, ConLecheX86.Prove.Walk.LiftCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.wT, ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA, ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.F2.Prove.View.irTailW, emp_sepConj]
    rw [h14', h15']
    xentU
  ·
    intro a s hg
    exact hg

theorem abs1I_of_nativeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {dm nd : Nat} {entry : Int64} (hnd : 32 ≤ nd)
    (hdm : 48 + dm ≤ cStackSlack)
    (hn : ∀ st0 vi0 dd, (ConLecheX86.F2.Prove.Walk.walkAbs1C (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) dm dd).Meets (dd + 32) entry) :
    (ConLecheX86.F2.Prove.F7.Infer.abs1I (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2
  exact fix1_ofM M L (nd := nd) a.σ.store a.x.tv hdm
    (meets_area (hn a.σ.store a.x.tv (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 32))) a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 32 + 32) by
      omega, rfl, rfl⟩ hacc hstk

end ConLecheX86.F2.Compose.Bridge.AbsKnotM
