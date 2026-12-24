import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.DabsKnot152
import ConLecheX86.F2.Prove.F11.DabsTwo
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPiBehind
import ConLecheX86.F2.Prove.Store.MkPiTags
import ConLecheX86.F2.Prove.Store.MkPiNew
import ConLecheX86.F2.Prove.Store.MkPiTable
import ConLecheX86.F2.Prove.Store.MkLetBehind2
import ConLecheX86.F2.Prove.Store.MkLetTable2
import ConLecheX86.F2.Prove.Store.MkLetNode2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Compose.Bridge.KeptNum

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg FreshFrom)

namespace ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs
open ConLecheX86.F2.Prove.F11.TargetAbs.Knot152
open ConLecheX86.F2.Compose.Bridge.KeptNum
open ConLecheX86.F2.Prove.F11.TargetAbs.Both (taBothC)
open ConLecheX86.F2.Prove.Walk (TwoWalk TwoAcc)
open_if_ns ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

variable [XHost]

theorem fixTa_ofM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm : Nat} {entry : Int64}
    (hD : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (st0 : Store) (vi0 : StoreTImg), (taBothC (taV vi0 st0) dm).Meets 0 entry)
    (hdm : 48 + dm ≤ cStackSlack)
    (st0 : Store) (vi0 : T.V.T.Img) :
    (fixTa T st0 vi0).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine (h st0 vi0) ?_
  intro y t _m _R hargs hacc _hm
  have h14 := hargs.1.1
  have h15 := hargs.1.2.1
  have hdi := hargs.1.2.2.1.1
  have hsi := hargs.1.2.2.1.2.1
  have hdx := hargs.1.2.2.1.2.2.1
  have hcx := hargs.1.2.2.1.2.2.2.1
  have hlive := hargs.1.2.2.1.2.2.2.2.1
  have hshape := hargs.1.2.2.1.2.2.2.2.2.1
  have hhv := hargs.1.2.2.1.2.2.2.2.2.2.1
  have hholes := hargs.1.2.2.1.2.2.2.2.2.2.2
  have hrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe y.x y.σ := hargs.1.2.2.2.1
  have hslack := hargs.1.2.2.2.2.2.2.1
  have hneed := hargs.1.2.2.2.2.2.2.2
  have hst0 := hargs.2.1
  have hvi0 := hargs.2.2
  obtain ⟨hso, hwt, henv, hh, -⟩ :
      StoreImgOK2 y.σ.store y.x.img ∧ wT.ok y.σ.store y.x.img y.x.tv ∧
        wEnvOK y.fe y.σ.store y.x.img y.x.env ∧ ConLecheX86.Prove.View.hOKW y.fe y.σ.store y.x.hs ∧
        ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := id hrep
  have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hrep.2.2.2.2
  obtain ⟨⟨hsa, hta, hea, hra, hka'⟩, ⟨hrd1, hrd2, hrd3⟩, harea⟩ :
      (StoreAcc2 y.B y.S y.x.img ∧ wT.acc y.S y.x.tv ∧ wEnvAcc y.S y.B y.x.env ∧
          RdOK (y.S + 8192#64) (4 * y.x.hs.length) ∧ ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept) ∧
        TaK.acc y.a ∧ StackArea y.lo t.noMem.regs.rsp.toBitVec := hacc
  have hde : (y.σ.store.decodeE y.a.e).isSome := liveE_decodes hso.wf hlive
  have hdi' : (y.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat).isSome := by rw [hdi]; exact hde
  have hhl : HolesLive (IbList.hs y.a.hv) y.σ.store := fun c hc => liveE_decodes hso.wf (hholes c hc)
  have he32 : y.a.e < 2 ^ 32 := (MkApp.kid_facts2 hso hde).2.2
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv, y.a.p, y.a.lvls, y.a.a, y.a.hdr, y.a.msw, y.a.hl, y.a.hv,
      y.lim, twoOf y.x.kept, y.lo⟩,
    wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      othersTwo M y.S y.x.kept ∗ FuelCell y.S y.φ ∗ TowerCell y.S y.e, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ he => he⟩
  ·
    simp only [fixTa, targetAbsK, ConLecheX86.F2.Prove.F7.rmC, taBothC, taSig, TaK.cells, taV, freshT, dwT, wTg,
      ConLecheX86.F2.Prove.F7.KCells, KnotWords, LimitCell, TwoWalk, ConLecheX86.F2.Prove.View.WholeM.wholeKView, cells_twoOf, ConLecheX86.F2.Prove.View.wT]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15, door_pre]
    simp only [sepConj_assoc]
    exact entails_refl _
  ·
    refine ⟨⟨hsi, hdx, hcx, hso, ⟨⟨⟨hwt, ?_⟩, ?_⟩, ?_⟩, ?_, hdi', hshape, hhv, ?_, numOK _, ?_, ?_⟩, twoOK hkept hka'⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show DeclWordOK2 y.σ.store y.x.img.us
      exact hD y.fe y.x y.σ hrep
    · show FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · show t.noMem.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact he32
    · exact hhl
    · show y.lo.toNat + 48 + dm ≤ y.lim.toNat
      lia
    · show y.lo.toNat + 192 ≤ t.noMem.regs.rsp.toBitVec.toNat
      exact hneed
  ·
    refine ⟨?_, hta, ?_, hrd1, hrd2, hrd3, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show TwoAcc t.noMem.regs.r14.toBitVec (twoOf y.x.kept)
      rw [h14]; exact twoAcc_of hkept hka' hsa.1
  ·
    intro s
    simp only [taBothC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun c' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, _, hgr, hc', hwb⟩ => ?_
    have hrun' : taw y.a.p.memberNames y.a.lvls (IbList.hs y.a.hv) y.a.e y.σ.store =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi]; exact hrun
    obtain ⟨hwf', hext, hdec'⟩ := taw_grows y.a.p.memberNames y.a.lvls (IbList.hs y.a.hv) y.a.e
      y.σ.store _ st' hso.wf hhl hde hrun'
    have hfields := taw_fields y.a.p.memberNames y.a.lvls (IbList.hs y.a.hv) y.a.e
      y.σ.store _ st' hrun'
    have hnew' : FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : wTGeom y.x.tv vi' := by rw [← hvi0] at hgeo; exact hgeo
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' hfields
        (taw_rstep y.a.p.memberNames y.a.lvls (IbList.hs y.a.hv) hso.wf hhl hde hrun').2.2.2
    have hkk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first
      | exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
      | exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hext hstep
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat
      (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi', y.x.env, setTwo y.x.kept c' hc', y.x.hs⟩ :
        KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, live_of_decodes hdec'⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        keptOK_setTwo hkk c' hc'⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hgeo', rfl, rfl, geom_setTwo _ c' hc' hkept.1.walkLen⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · simp only [taSig, TaK.cells, taV, freshT, dwT, wTg, ConLecheX86.F2.Prove.F7.KCells,
        KnotWords, LimitCell, TwoWalk, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.wT]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15, cells_setTwo _ _ _ _ _ _ hwb, ← door_post]
      simp only [sepConj_assoc]
      exact entails_refl _
    · show @ConLecheX86.Model.Ind.targetAbsF2 RState I y.a.p.memberNames y.a.lvls (IbList.hs y.a.hv) y.a.e
          y.σ = .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' })
      exact targetAbs_run ⟨_, K, I, I_eq, cn⟩ y.a.p.memberNames y.a.lvls (IbList.hs y.a.hv)
        (σ := y.σ) hso.wf hhl hde he32 hrun'

/-! ## The bridge -/

theorem targetAbsK_of_nativeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm : Nat} {entry : Int64}
    (h : ∀ (st0 : Store) (vi0 : StoreTImg), (taBothC (taV vi0 st0) dm).Meets 0 entry)
    (hdm : 48 + dm ≤ cStackSlack) :
    (targetAbsK T).Meets 0 entry := by
  have hD : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ →
      DeclWordOK2 σ.store x.img.us := by
    rw [hV]; exact ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L
  intro a R ra t hcall hargs hacc hstk
  exact fixTa_ofM M L T hV hD h hdm
    a.σ.store a.x.tv a R ra t hcall ⟨hargs, rfl, rfl⟩ hacc hstk

end ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M
