import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F11 (TierI)
open ConLecheX86.Model.Ind (IndCtx instantiate1FastF2 coreWalkFuel)

namespace ConLecheX86.F2.Compose.Bridge.L38
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.L38

variable [XHost]

/-- `Dread.inst1C`'s form at the map's whole view and a context `I`. -/
def inst1IM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (I : IndCtx RState) (nd : Nat) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.HHN) :=
  ConLecheX86.F2.Prove.F7.rmC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    { regs := HHN.regs, res := resH, need := nd }
    (fun x _ _ => @instantiate1FastF2 RState I coreWalkFuel x.e x.v x.d) fuelTop

/-- The form at one reservation `dd`, the entry's store `st0`, tables image `vi0` and memo table image `g0`. -/
def fixIM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (I : IndCtx RState) (nd dd : Nat) (st0 : Store) (vi0 : StoreTImg)
    (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.HHN) :=
  { inst1IM M L I nd with
    args := fun a t => (inst1IM M L I nd).args a t ∧ a.S.toNat + 468 < 2 ^ 64 ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

abbrev restIrWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ ConLecheX86.Prove.Kept.LGCells S k.l ∗ LitCell S k.lr ∗
    DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗
    ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem

set_option maxRecDepth 100000 in
omit [XHost] in
/-- The map's kept cells as the frame, the scratch words and the walk's cells. -/
theorem keptCellsW_irM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64)
    (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      ((restIrWM M S k ∗ irW S k) ∗ ConLecheX86.F2.Prove.View.walkCellsW S k) := by
  rw [ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split]
  simp only [ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Prove.View.irTailW, restIrWM, irW,
    ConLecheX86.F2.Compose.Bridge.KeptTblB.tblAll_split]
  ac_rfl

/-! ## The bridge at one reservation -/

set_option maxHeartbeats 4000000 in
/-- **The bridge at one reservation `dd`** (one `Contract.Meets.refine`). -/
theorem fixIM_of (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (I : IndCtx RState)
    (hIs : ∀ s, I.store s = s.store)
    (hIset : ∀ s st, I.setStore s st = { s with store := st }) {dm nd dd : Nat} {entry : Int64}
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us)
    (st0 : Store) (vi0 : StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnd : 32 ≤ nd)
    (h : (withArea (ConLecheX86.F2.Prove.Walk.Inst1N.inst1NC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0)
      dm dd) dd).Meets 0 entry) :
    (fixIM M L I nd dd st0 vi0 g0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hle, hlv⟩, hrep, -, -, hslack, hneed⟩, hS, hdd, hst0, hvi0, hg0⟩ := hargs
  have hdw := hD y.fe y.x y.σ hrep
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  have hkm : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hkept
  obtain ⟨hk, hmore⟩ := hkm
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Compose.Bridge.L38.dec_of_live hso.wf hle)
  obtain ⟨Ev, hEv⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Compose.Bridge.L38.dec_of_live hso.wf hlv)
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  refine ⟨(⟨y.σ.store, y.x.img, ((y.x.tv : StoreTImg), y.x.kept.mem), E, ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept, ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept, y.lim,
      ConLecheX86.F2.Prove.View.KeptW.irTop y.x.kept, ConLecheX86.F2.Prove.View.KeptW.irK y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.irOne y.x.kept, ConLecheX86.F2.Prove.View.KeptW.irK48 y.x.kept⟩, y.lo),
    ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      restIrWM M y.S y.x.kept ∗
      ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e, ?_, ?_, ?_, ?_,
      fun _ _ => trivial, ?_⟩
  ·
    simp only [fixIM, inst1IM, ConLecheX86.F2.Prove.F7.rmC, withArea, ConLecheX86.F2.Prove.Walk.Inst1N.inst1NC,
      ConLecheX86.F2.Prove.Walk.Inst1M.inst1C, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT,
      ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT, ConLecheX86.F2.Prove.F7.KCells,
      ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell, ConLecheX86.F2.Prove.Walk.Inst1M.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.wT, emp_sepConj]
    rw [keptCellsW_irM M, h14', h15']
    simp only [restIrWM, irW, ConLecheX86.F2.Prove.View.walkCellsW]
    xentU
  ·
    refine ⟨⟨hso, ⟨⟨⟨⟨hwt, ?_⟩, hdw⟩, ?_⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hmore.mem, ConLecheX86.F2.Compose.Bridge.KeptTblB.TblSame.at_kept hg0⟩, ?_, ?_, ?_, ?_,
      hk.walkLen, hmore.wfit, hk.stamps, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
    refine ⟨⟨?_, ⟨?_, by
      show ConLecheX86.F2.Prove.Kept.MemoTable.TblAcc t.noMem.regs.r14.toBitVec _
      rw [h14]; exact ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hka'⟩, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
  ·
    intro s
    simp only [withArea, ConLecheX86.F2.Prove.Walk.Inst1N.inst1NC, ConLecheX86.F2.Prove.Walk.Inst1M.inst1C,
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
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptNewT y.x.kept tp' kk' one' gen' ws' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2),
        y.x.hs⟩ :
        ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨model_ok I hIs hIset hrun',
      ⟨rfl, ConLecheX86.Compose.Bridge.L38.live_of_dec hdec'⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨{ hk1a with walkLen := hlen', stamps := hsl' }, { hk1b with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hk1b.mem htok' hts' hg0 }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after hts' hg0⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.Walk.Inst1M.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.wT,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg,
      ConLecheX86.F2.Prove.Kept.MemoTable.imT, emp_sepConj]
    rw [keptCellsW_irM M, h14', h15']
    simp only [restIrWM, irW, ConLecheX86.F2.Prove.View.walkCellsW, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptNewT]
    rw [ConLecheX86.F2.Compose.Bridge.KeptTblB.cells_after, ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after hts' hg0]
    xentU
  ·
    rintro a s ⟨ha, h1, h2, h3, h4⟩
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h1, h2, h3, h4⟩

/-! ## The bridge -/

/-- **The bridge at the map's whole view `WholeM.wholeKView M L` and a context `I`** whose store and setStore are `RState`'s: the native
contract at every entry store, tables image and reservation gives the knot form with the gap `withSFit`. -/
theorem inst1I_of_nativeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (I : IndCtx RState)
    (hIs : ∀ s, I.store s = s.store)
    (hIset : ∀ s st, I.setStore s st = { s with store := st })
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) {dm nd : Nat} {entry : Int64}
    (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn : ∀ st0 vi0 g dd, (ConLecheX86.F2.Prove.Walk.Inst1N.inst1NC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g)
      dm dd).Meets dd entry) :
    (withSFit (inst1IM M L I nd)).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.1.2.2.2.2.2.2.2
  exact fixIM_of M L I hIs hIset hD a.σ.store a.x.tv a.x.kept.mem hdm hnd
    (meets_area (hn a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat))) a R ra t hcall
    ⟨hargs.1, hargs.2, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by
      omega, rfl, rfl, rfl⟩ hacc hstk

theorem inst1C_of_nativeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) {nd dm : Nat}
    (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn : ∀ st0 vi0 g dd, (ConLecheX86.F2.Prove.Walk.Inst1N.inst1NC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g)
      dm dd).Meets dd (Kraken.Labels.label! "inst1_m")) :
    (withSFit (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd)).Meets 0 (Kraken.Labels.label! "inst1_m") := by
  obtain ⟨V, K, I, hI, hc⟩ := T
  dsimp only at hTV
  subst hTV
  exact inst1I_of_nativeM M L I (ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, hI, hc⟩)
    (ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, hI, hc⟩) hD hnd hdm hn

theorem inst1C_of_calleesM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) {nd dm : Nat}
    (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hcal : ∀ st0 i0, ConLecheX86.F2.Prove.Walk.CalleesM
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0)
      dm)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) :
    (withSFit (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd)).Meets 0 (Kraken.Labels.label! "inst1_m") :=
  inst1C_of_nativeM M L T hTV hD hnd hdm fun st0 vi0 g dd =>
    let ⟨_, _, hkm, hkp⟩ := ConLecheX86.F2.Prove.Walk.go_infix hk
    inst1NC_meets_of_inst1C (ConLecheX86.F2.Prove.Walk.Inst1M.inst1M_meets_text hk (hcal st0 vi0)
      (ConLecheX86.F2.Prove.Walk.go_meets (hcal st0 vi0) hkm hkp) g dd)

end ConLecheX86.F2.Compose.Bridge.L38
