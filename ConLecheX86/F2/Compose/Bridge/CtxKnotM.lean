import ConLecheX86.F2.Prove.Ctx.CtxOpenF
import X86WP.Mech.Conseq
import X86WP.Heap.Extra
import ConLecheX86.F2.Compose.Bridge.CtxKept
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Compose.Bridge.AbsKnotM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Prove.Ctx.CtxNest
import ConLecheX86.F2.Prove.Ctx.CtxOpenS
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.CtxF2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Walk.ClGrows
import ConLecheX86.F2.Prove.Walk.CtxCloseC
import ConLecheX86.Hand.Kept.DoorEach
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Link ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Hand.Kept (FrCtx.cells FrCtx.tabCells FrCtx.placeCells FrCtx.scr)
open ConLecheX86.F2.Compose.Bridge.CtxKept

namespace ConLecheX86.F2.Compose.Bridge.CtxKnotM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## `ctx_close` -/

/-- The tenant behind a closing: the closing walk's word, and the words of the largest places but the number of names. -/
def placed (c : ConLecheX86.Hand.Kept.FrCtx.Img) (low : BitVec 32) (pw : ConLecheX86.F2.Prove.Walk.PW) : ConLecheX86.Hand.Kept.FrCtx.Img :=
  { c with low := low, first := pw.first, left := pw.left, ser := pw.ser, sers := pw.sers, tab := pw.tab }

/-- **The kept clause behind a closing**, whose words of the largest places have their clause. -/
theorem keptOKW_place {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (low : BitVec 32) {pw : ConLecheX86.F2.Prove.Walk.PW}
    (hpw : ConLecheX86.F2.Prove.Walk.PwIn σ.store σ.opened pw) (w : BitVec 64) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (setCn k (placed k.mem.fr.ctx low pw) ⟨pw.nst, hpw.num⟩ w) σ :=
  have hc := ctxOK_of h
  ⟨{ h.1 with }, { h.2 with mem := ⟨h.2.mem.1, frOK_setCtx (o := σ.opened) (l := σ.lows) h.2.mem.2 ⟨hc.1, hc.2.1, hpw.tab, hc.2.2.2⟩⟩ }⟩

/-- The knot form at one reservation `dd` (the grant is `dd + 16`), the entry's store `st0` and tables image `vi0`. -/
noncomputable def fixC (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd dd : Nat) (st0 : Store)
    (vi0 : StoreTImg) : Contract (ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.F2.Prove.F7.CA) :=
  { ConLecheX86.F2.Prove.F7.ctxCloseC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd with
    args := fun a t => (ConLecheX86.F2.Prove.F7.ctxCloseC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + (dd + 16) ∧ a.σ.store = st0 ∧ a.x.tv = vi0 }

set_option maxHeartbeats 4000000 in
/-- **The bridge of `ctx_close` at one reservation `dd`.** -/
theorem fixC_of (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {dm nd dd : Nat}
    {entry : Int64} (st0 : Store) (vi0 : StoreTImg) (hdm : 48 + dm ≤ cStackSlack) (hdm32 : 32 ≤ dm)
    (h : (withArea (ConLecheX86.F2.Prove.Walk.ctxCloseC (ConLecheX86.Hand.Kept.WkTab.doorR (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0)) dm dd) (dd + 16)).Meets 0 entry) :
    (fixC M L nd dd st0 vi0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨⟨⟨h14, h15, ⟨hdi, hsi, hdx, hle⟩, hrep, -, -, hslack, -⟩, -⟩, hnest⟩, hsp, hst0, hvi0⟩ := hargs
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  have hDw : DeclWordOK2 y.σ.store y.x.img.us := (show ConLecheX86.F2.Prove.F7.EnvOKW y.fe y.σ.store y.x.img y.x.env from henv).decls
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  have hkm : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hkept
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  have hcx := ctxOK_of hkm
  have hcxa := ctxAcc_of hka'
  have hnum : ConLecheX86.F2.Prove.Walk.Wn.NumAcc y.S := (ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hka').num
  have hE := ConLecheX86.Compose.Bridge.AbsKnot.decode_of_liveA hso.wf hle
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hclose : ConLecheX86.F2.Prove.Walk.CloseOK y.σ.store y.x.img.us (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.ws y.S y.a.d y.a.vs
      y.σ.opened y.σ.lows (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.top := by
    refine ConLecheX86.F2.Prove.Ctx.closeOK_of_nest hcx.2.1 (fun p v hp h0 => (hkm.1.krel.t12.pl p v hp h0).2) ?_ hnest.bnd ?_ hnest.pos hnest.near hnest.far hnest.low
    · have hw := hcxa.1
      rw [hcx.len] at hw
      exact fun j hj => XHost.wr_rd _ (hw j hj)
    · rw [← hsi]; exact BitVec.isLt _
  refine ⟨(⟨⟨y.σ.store, y.x.img, (y.x.tv : StoreTImg), ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept, ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept, y.lim⟩, y.a.vs, (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.low,
      (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.ws, y.σ.opened, y.σ.lows,
      ⟨(ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.top, (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.first,
        (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.left, (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.ser,
        (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.sers, (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.tab,
        (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).num.1, 0, []⟩, ConLecheX86.F2.Prove.View.KeptW.irK48 y.x.kept⟩, y.lo),
    ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      restCd M y.S y.x.kept ∗ FrCtx.scr y.S ∗ ConLecheX86.F2.Prove.Ctx.FvCells y.S (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx.fv ∗
      ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    simp only [fixC, ConLecheX86.F2.Prove.F7.ctxCloseC, ConLecheX86.F2.Prove.F7.ctxCloseK, ConLecheX86.F2.Prove.F7.rmCF, ConLecheX86.F2.Prove.F7.rmCX,
      ConLecheX86.F2.Prove.F7.rmC, withArea, ConLecheX86.F2.Prove.Walk.ctxCloseC, ConLecheX86.F2.Prove.Walk.CxCellsB,
      ConLecheX86.Prove.Walk.LiftCells, ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT,
      ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.F7.KCells, KnotWords, LimitCell, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      keptCellsW_cn, restCn_door, ConLecheX86.Hand.Kept.WkTab.doorR, ConLecheX86.F2.Prove.View.walkCellsW, ConLecheX86.F2.Prove.Walk.PwCellsB, FrCtx.cells, FrCtx.tabCells, FrCtx.placeCells, ConLecheX86.F2.Prove.View.wT, emp_sepConj]
    rw [h14', h15']
    xentU
  ·
    refine ⟨⟨hso, ⟨⟨⟨hwt, ?_⟩, hDw⟩, ?_⟩, ?_, ?_, hdx, ?_, ⟨hcx.2.2.1, (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).num.2⟩, ?_, hkm.1.walkLen, hkm.2.wfit, hkm.1.stamps, ?_, hdm32, ?_, ?_⟩, ?_⟩
    · show ConLecheX86.F2.Prove.View.wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso hE).2.2
    · rw [hdi]; exact hE
    · show ConLecheX86.F2.Prove.Walk.CloseOK y.σ.store y.x.img.us _ t.noMem.regs.r14.toBitVec t.noMem.regs.rsi.toBitVec.toNat y.a.vs y.σ.opened y.σ.lows _
      rw [hsi, show t.noMem.regs.r14.toBitVec = y.S from h14]; exact hclose
    · show ConLecheX86.F2.Prove.Walk.Wn.NumGeom t.noMem.regs.r14.toBitVec
      rw [h14]; exact hnum.2.1
    · show 48 + dm ≤ y.lim.toNat
      lia
    · show 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      have : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + (dd + 16) := hsp
      lia
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 32 + dm ≤ dd + y.lim.toNat
      have : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + (dd + 16) := hsp
      lia
    · show y.lo.toNat + (dd + 16) ≤ t.noMem.regs.rsp.toBitVec.toNat
      have : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + (dd + 16) := hsp
      lia
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := hka'.2.2.2.2.2.1
      rw [hkm.1.walkLen] at hw
      exact hw
    · show ConLecheX86.F2.Prove.Ctx.PlaceAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact hcxa.2.2.1
    · show WrOK (t.noMem.regs.r14.toBitVec + ConLecheX86.F2.Prove.Walk.Wn.oWn) (8 * ConLecheX86.F2.Prove.Walk.Wn.wnWords) ∧
        ConLecheX86.Hand.Kept.WkTab.WkAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact ⟨hnum.1, hnum.2.2⟩
  ·
    intro s
    simp only [withArea, ConLecheX86.F2.Prove.Walk.ctxCloseC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun low' =>
      Entails.sepExists_elim fun pw' => Entails.sepExists_elim fun c48' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, _, hgr, hlen', hsl', _, hpt, _, hpw⟩ => ?_
    have hnew' : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : ConLecheX86.F2.Prove.View.wTGeom y.x.tv vi' := by rw [← hvi0] at hgeo; exact hgeo
    have hrun' : ConLecheX86.Model.closeWF2 y.a.d y.a.vs y.a.e 0 y.σ.store = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hsi]; exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := ConLecheX86.F2.Prove.Walk.closeWF2_grows hso.wf hE hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' := ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
      (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hk1 : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi', y.x.env,
          ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA
            (setCn y.x.kept (placed (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx low' pw') ⟨pw'.nst, hpw.num⟩ c48') gen' ws', y.x.hs⟩ :
        ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨ConLecheX86.Compose.Bridge.AbsKnot.runW_ofA hrun', ⟨rfl, ConLecheX86.Compose.Bridge.AbsKnot.live_of_decodeA hdec'⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext, ConLecheX86.F2.Compose.Bridge.AbsKnotM.keptOK_walkAM (keptOKW_place hk1 low' hpw c48') hlen' hsl'⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hkm.1.walkLen.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          memSame_setCn y.x.kept (c := placed (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx low' pw') ⟨pw'.nst, hpw.num⟩ c48' rfl⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, LimitCell, ConLecheX86.F2.Prove.Walk.CxCellsB, ConLecheX86.Prove.Walk.LiftCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, keptCellsW_close, restCn_door, ConLecheX86.Hand.Kept.WkTab.doorR, ConLecheX86.F2.Prove.Walk.PwCellsB, placed,
      FrCtx.cells, FrCtx.tabCells, FrCtx.placeCells, ConLecheX86.F2.Prove.View.wT, ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA, ConLecheX86.F2.Compose.Bridge.freshT,
      ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, emp_sepConj]
    rw [h14', h15', hpt]
    xentU
  ·
    intro a s hg
    exact hg

theorem ctxCloseK_of_native (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {dm nd : Nat}
    {entry : Int64} (hnd : 48 ≤ nd) (hdm : 48 + dm ≤ cStackSlack) (hdm32 : 32 ≤ dm)
    (hn : ∀ st0 vi0 dd, 32 ≤ dd → (ConLecheX86.F2.Prove.Walk.ctxCloseC (ConLecheX86.Hand.Kept.WkTab.doorR (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0)) dm dd).Meets (dd + 16) entry) :
    (ConLecheX86.F2.Prove.F7.ctxCloseC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.1.1.2.2.2.2.2.2.2
  exact fixC_of M L (nd := nd) a.σ.store a.x.tv hdm hdm32
    (meets_area (hn a.σ.store a.x.tv (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 16) (by lia))) a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 16 + 16) by
      lia, rfl, rfl⟩ hacc hstk

/-! ## `ctx_open` -/

omit [XHost] in
/-- Six bound values, the stack area and the frame, taken apart. -/
theorem ex6_elim {α β γ δ ε ζ : Type} {φ : α → β → γ → δ → ε → ζ → Prop} {P : α → β → γ → δ → ε → ζ → SepProp} {N F Q : SepProp}
    (h : ∀ a b c d e f, φ a b c d e f → P a b c d e f ∗ N ∗ F ⊢ Q) :
    ((∃∗ a : α, ∃∗ b : β, ∃∗ c : γ, ∃∗ d : δ, ∃∗ e : ε, ∃∗ f : ζ, ⌜φ a b c d e f⌝ ∗ P a b c d e f) ∗ N) ∗ F ⊢ Q := by
  simp only [sepExists_sepConj_left]
  refine Entails.sepExists_elim fun a => Entails.sepExists_elim fun b => Entails.sepExists_elim fun c => Entails.sepExists_elim fun d =>
    Entails.sepExists_elim fun e => Entails.sepExists_elim fun f => ?_
  simp only [sepConj_assoc]
  exact Entails.pure_left fun hp => h a b c d e f hp

theorem exF_elim {α : Type} {φ : α → Prop} {P N F Q : SepProp} {C : α → SepProp} (h : ∀ a, φ a → (P ∗ N) ∗ (C a ∗ F) ⊢ Q) :
    ((∃∗ a, ⌜φ a⌝ ∗ (P ∗ C a)) ∗ N) ∗ F ⊢ Q := by
  simp only [sepExists_sepConj_left]
  refine Entails.sepExists_elim fun a => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.pure_left fun hp => entails_trans (Entails.of_eq ?_) (h a hp)
  ac_rfl

/-- What the names given say of a variable that stands among them. -/
theorem fv_of_tab {st : Store} {opened : List Handle} {lows : List Nat} {top : BitVec 64} {ws us : List (BitVec 32)}
    (hT : ConLecheX86.F2.Prove.Ctx.CtxTab st opened lows top ws) (hP : ConLecheX86.F2.Prove.Ctx.CtxPlaces opened us) :
    ∀ (p : Nat) (w : Handle), opened[p]? = some w → w ≠ 0 → ConLecheX86.F2.Prove.Kept.isFv st w = true ∧ (us.getD (w + 5) 0#32).toNat = p := fun p w hp h0 => by
  obtain ⟨T, hv⟩ := hT.name p w hp h0
  exact ⟨by unfold ConLecheX86.F2.Prove.Kept.isFv; rw [ConLecheX86.Link.node?_of_viewE hv], hP p w hp h0⟩

/-- The knot form at the entry's tables image `vi0`. -/
noncomputable def fixO (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd : Nat) (vi0 : StoreTImg) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.F2.Prove.F7.OA) :=
  { ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd with
    args := fun a t => (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t ∧ a.x.tv = vi0 }

set_option maxHeartbeats 4000000 in
/-- **The bridge of `ctx_open`** at the entry's tables image. -/
theorem fixO_of (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd n : Nat}
    {entry : Int64} (vi0 : StoreTImg) (hnd : n ≤ nd)
    (h : (withArea (ConLecheX86.F2.Prove.Ctx.ctxOpenF (viewO vi0)) n).Meets 0 entry) :
    (fixO M L nd vi0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨⟨⟨h14, h15, ⟨hdi, hsi, hdx, hle⟩, hrep, -, -, hslack, hneed⟩, -⟩, hafter⟩, hvi0⟩ := hargs
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  have hDw : DeclWordOK2 y.σ.store y.x.img.us := (show ConLecheX86.F2.Prove.F7.EnvOKW y.fe y.σ.store y.x.img y.x.env from henv).decls
  obtain ⟨⟨hsa, hta, -, -, hka⟩, -, harea⟩ := hacc
  have hkm : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hkept
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  obtain ⟨c, hc⟩ : ∃ c : ConLecheX86.Hand.Kept.FrCtx.Img, (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.ctx = c := ⟨_, rfl⟩
  have hcx := ctxOK_of hkm
  have hcxa := ctxAcc_of hka'
  rw [hc] at hcx hcxa
  have hmq : (ConLecheX86.F2.Prove.View.KeptW.mem y.x.kept).fr.xs.w.mqPlace = y.σ.hm.w.mqPlace := by rw [(xsOK_of hkm).words]
  have hE := ConLecheX86.Compose.Bridge.AbsKnot.decode_of_liveA hso.wf hle
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hfirst : decide (t.regs.rdx.toBitVec = 0#64) = y.a.first := by
    cases hf : y.a.first with
    | true => exact decide_eq_true (hdx.mp hf)
    | false => exact decide_eq_false fun h0 => by rw [hdx.mpr h0] at hf; exact nomatch hf
  obtain ⟨F, hF⟩ : ∃ F : SepProp, F = (ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      restCq M y.S y.x.kept ∗ ConLecheX86.F2.Prove.View.walkCellsW y.S y.x.kept ∗ FrCtx.scr y.S ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e) := ⟨_, rfl⟩
  refine ⟨(⟨⟨⟨y.σ.store, y.x.img, (y.x.tv : StoreTImg)⟩, y.σ.opened, y.σ.lows, c.top,
      c.low, c.ws, c.first, c.left, c.ser, c.sers, c.tab, y.σ.hm.w.mqPlace⟩, c.fv⟩, y.lo),
    F,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    simp only [fixO, ConLecheX86.F2.Prove.F7.ctxOpenC, ConLecheX86.F2.Prove.F7.ctxOpenK, ConLecheX86.F2.Prove.F7.rmCF, ConLecheX86.F2.Prove.F7.rmCX,
      ConLecheX86.F2.Prove.F7.rmC, withArea, ConLecheX86.F2.Prove.Ctx.ctxOpenF, ConLecheX86.F2.Prove.Ctx.ctxOpenC, ConLecheX86.F2.Prove.Ctx.CtxCells,
      viewO, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      keptCellsW_cq, FrCtx.cells, FrCtx.tabCells, FrCtx.placeCells, ConLecheX86.F2.Prove.View.wT, emp_sepConj]
    rw [h14', h15', hc, hmq, hF]
    xentU
  ·
    refine ⟨⟨⟨hso, ⟨⟨hwt, ?_⟩, hDw⟩, ?_, hcx.2.1, fun p v hp h0 => (hkm.1.krel.t12.pl p v hp h0).2, hcx.2.2.1, fun hz hd => ?_⟩, hcx.2.2.2⟩, ?_⟩
    · show ConLecheX86.F2.Prove.View.wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · rw [hsi]; exact hE
    · have hf : y.a.first = false := by
        cases hf : y.a.first with
        | false => rfl
        | true => exact absurd (hdx.mp hf) hz
      have hd' : y.a.d < 65536 := by rw [← hdi]; exact hd
      obtain ⟨h1, h2⟩ := hafter hf
      obtain ⟨u, h3, h4⟩ := h2 (Nat.le_of_lt hd')
      rw [hdi]
      exact ⟨h1, u, h3, h4⟩
    · show y.lo.toNat + n ≤ t.noMem.regs.rsp.toBitVec.toNat
      have : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
      lia
  ·
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := hcxa.1
      rw [hcx.len] at hw
      show WrOK (t.noMem.regs.r14.toBitVec + 277872640#64) (4 * 262144)
      rw [h14]; exact hw
    · show WrOK (t.noMem.regs.r14.toBitVec + 54525952#64) (8 * 65536)
      rw [h14]; exact hcxa.2.2.1.1
    · show ConLecheX86.F2.Prove.Ctx.FvAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact hcxa.2.2.2
  ·
    intro s
    refine exF_elim fun fv' hfv' => ?_
    refine ex6_elim fun st' img' (vi' : StoreTImg) top' ws' sers' ⟨hrun, hsoP, ⟨⟨hvokP, hgeo⟩, _⟩, _, hgr, hso', hfr, _, htab, hpl, hplc⟩ => ?_
    have hfv1 := hfv' _ _ hrun
    simp only [MachineData.noMem] at hrun hsoP hvokP htab hpl hplc
    rw [hdi, hsi] at hrun
    rw [hdi] at hsoP hvokP htab hpl hplc
    rw [hfirst] at htab
    obtain ⟨v, hv⟩ : ∃ v, s.regs.rax.toBitVec.toNat = v := ⟨_, rfl⟩
    rw [hv] at hrun hsoP hvokP htab hpl hplc
    have hgeo' : ConLecheX86.F2.Prove.View.wTGeom y.x.tv vi' := by rw [← hvi0] at hgeo; exact hgeo
    obtain ⟨hdlt, -, hgrows, ⟨i, hview⟩, hvars⟩ := ConLecheX86.F2.Prove.Ctx.openS_facts hso.wf2 hE hrun
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hnew : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := fun g e hg hn w hw => by
      obtain ⟨j, hj⟩ := hvars g e hg hn
      rw [hj] at hw
      have hw2 : w = 2 := by
        unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw
        simpa [Node.small, ConLecheX86.Prove.F7.cacheWords] using hw
      rw [hw2]; exact hfr g e hg hn
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' := ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
      (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hk1 : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    have hfv : ConLecheX86.F2.Prove.Kept.isFv st' v = true := by unfold ConLecheX86.F2.Prove.Kept.isFv; rw [ConLecheX86.Link.node?_of_viewE hview]
    obtain ⟨P, hP⟩ : ∃ P, P = ConLecheX86.F2.Prove.Ctx.placed img' y.a.d v := ⟨_, rfl⟩
    have hPi : P = { img' with us := P.us } := by rw [hP]; unfold ConLecheX86.F2.Prove.Ctx.placed; split <;> rfl
    have hPlen : P.us.length = img'.us.length := by
      rw [hP]; unfold ConLecheX86.F2.Prove.Ctx.placed; split
      · exact List.length_set ..
      · rfl
    have hPus : ∀ j : Nat, j ≠ v + 5 → P.us.getD j 0#32 = img'.us.getD j 0#32 := fun j hj => by
      rw [hP]; unfold ConLecheX86.F2.Prove.Ctx.placed; split
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
      · rfl
    rw [← hP] at hsoP hvokP hpl
    have hput : ConLecheX86.F2.Compose.Bridge.Kept.StorePut st' st' img' P := ⟨rfl, hPi, hPlen, fun j => by
      by_cases hj : j = v + 5
      · exact .inr (.inr ⟨v, .inr hj, (ConLecheX86.F2.Prove.Kept.isE_of_isFv hfv).1, (ConLecheX86.F2.Prove.Kept.isE_of_isFv hfv).2⟩)
      · exact .inl (hPus j hj)⟩
    have henv1 := L.env_step henv hso hext hstep
    have henv2 := (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M L).env_put henv1 hso' hsoP hput
    have hcx' : ConLecheX86.Hand.Kept.FrCtx.OK y.fe { ({ y.σ with store := st' } : RState) with
        opened := ConLecheX86.F2.Prove.Ctx.openedAt y.σ.opened y.a.d v, lows := ConLecheX86.F2.Prove.Ctx.lowsAt y.σ.lows y.a.d v y.a.first,
          hm := { y.σ.hm with w := { y.σ.hm.w with mqPlace := ConLecheX86.F2.Prove.Ctx.mqAt st' y.σ.opened y.σ.hm.w.mqPlace y.a.d v } } }
        ⟨top', c.low, ws', c.first, c.left, c.ser, sers', c.tab, fv'⟩ := ⟨hcx.1, htab, hplc, hfv1⟩
    have hk2 := keptOKW_open hk1 hso' hfv hPlen hPus (fv_of_tab htab hpl) hcx'
    rw [← hPi] at hk2
    have hsame : ConLecheX86.Hand.Kept.FrCtx.Same c
        ⟨top', c.low, ws', c.first, c.left, c.ser, sers', c.tab, fv'⟩ := hcx.len.trans htab.len.symm
    have hmodel : ConLecheX86.F2.Prove.F7.openC ConLecheX86.F2.Prove.F7.opF2 y.a.d y.a.T y.a.first y.σ =
        .ok (v, { ({ y.σ with store := st' } : RState) with
          opened := ConLecheX86.F2.Prove.Ctx.openedAt y.σ.opened y.a.d v, lows := ConLecheX86.F2.Prove.Ctx.lowsAt y.σ.lows y.a.d v y.a.first,
          hm := { y.σ.hm with w := { y.σ.hm.w with mqPlace := ConLecheX86.F2.Prove.Ctx.mqAt st' y.σ.opened y.σ.hm.w.mqPlace y.a.d v } } }) := by
      have h1 := ConLecheX86.F2.Prove.Ctx.openC_run (mk := mkEF2) (fun hs => ConLecheX86.Link.liftW_ok.mpr ⟨_, hs, rfl⟩) (first := y.a.first) hrun hext.ctx
      rw [ConLecheX86.F2.Prove.Ctx.nameS_eq] at h1
      exact h1
    refine Entails.sepExists_right v (Entails.sepExists_right { ({ y.σ with store := st' } : RState) with
          opened := ConLecheX86.F2.Prove.Ctx.openedAt y.σ.opened y.a.d v, lows := ConLecheX86.F2.Prove.Ctx.lowsAt y.σ.lows y.a.d v y.a.first,
          hm := { y.σ.hm with w := { y.σ.hm.w with mqPlace := ConLecheX86.F2.Prove.Ctx.mqAt st' y.σ.opened y.σ.hm.w.mqPlace y.a.d v } } }
      (Entails.sepExists_right (⟨P, vi', y.x.env,
          setCq y.x.kept ⟨top', c.low, ws', c.first, c.left, c.ser, sers', c.tab, fv'⟩ (ConLecheX86.F2.Prove.Ctx.mqAt st' y.σ.opened y.σ.hm.w.mqPlace y.a.d v), y.x.hs⟩ :
        ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    have hgP := ConLecheX86.F2.Compose.Bridge.Kept.geom_of_put hput
    refine entails_trans ?_ (pure_intro ⟨hmodel, ⟨hv, by show (st'.viewE? v).isSome = true; rw [hview]; rfl⟩,
      ⟨hsoP, hvokP, henv2, L.h_step hh hext, hk2⟩,
      ⟨⟨hgP.1.trans hgr.len, Nat.le_trans hgr.top hgP.2.1, by
          obtain ⟨⟨u1, u2, u3, u4, u5, u6⟩, v1, v2⟩ := hgP.2.2
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hgr.tabs
          exact ⟨⟨u1.trans t1, u2.trans t2, u3.trans t3, u4.trans t4, u5.trans t5, u6.trans t6⟩, v1.trans hgr.keep.1, v2.trans hgr.keep.2⟩⟩,
        hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, memSame_setCq y.x.kept _ (hc ▸ hsame)⟩⟩,
      hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (Store.Ext.refl st') (ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old)
        (ConLecheX86.F2.Compose.Bridge.Kept.storePut_pads hput)⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.Ctx.CtxCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, keptCellsW_setCq,
      FrCtx.cells, FrCtx.tabCells, FrCtx.placeCells, ConLecheX86.F2.Prove.View.wT, viewO, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, emp_sepConj]
    try simp only [MachineData.noMem]
    rw [h14', h15', hdi, hv, ← hP, hF]
    xentU
  ·
    intro a s hg
    exact hg

/-- **`ctx_open` in the knot form** from its native contract at a reservation `n`, for every need of at least `n`. -/
theorem ctxOpenK_of_native (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd n : Nat}
    {entry : Int64} (hnd : n ≤ nd) (hn : ∀ vi0, (ConLecheX86.F2.Prove.Ctx.ctxOpenF (viewO vi0)).Meets n entry) :
    (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  exact fixO_of M L (nd := nd) a.x.tv hnd (meets_area (hn a.x.tv)) a R ra t hcall ⟨hargs, rfl⟩ hacc hstk

end ConLecheX86.F2.Compose.Bridge.CtxKnotM
