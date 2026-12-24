import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Head.Ends
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Compose.Bridge.MkProjKM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.MakerKnot (storeStep_of_intern ext_of_intern bvarOK_of_intern2)

namespace ConLecheX86.F2.Compose.Supply.RunSupplyMk

variable [XHost]

/-- **`st_mk_app` as the head machine calls it**: the knot form, and the kept image is the old one. -/
theorem mkAppQ_of_mkAppCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.Head.mkAppQ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hla, hlb⟩, hrep, -, -, -, -⟩, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hda : (y.σ.store.decodeE y.a.a).isSome := ConLecheX86.Link.decodeE_isSome_of_view hso.wf hva
  have hdb : (y.σ.store.decodeE y.a.b).isSome := ConLecheX86.Link.decodeE_isSome_of_view hso.wf hvb
  refine ⟨⟨y.σ.store, y.x.img, y.a.a, y.a.b⟩,
    (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  · show _ ⊢ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    first | xentU | exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  · exact ⟨hso, hda, hdb, hdi, hsi⟩
  · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
    rw [h14, h15]
    exact hsa
  · intro s
    show (∃∗ st' : Store, ∃∗ img' : StoreImg2, _) ∗ _ ⊢ _
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgr⟩ => ?_
    have hmE : y.σ.store.internE2 (NodeE.app y.a.a y.a.b) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hm' : y.σ.store.intern2 (.e (NodeE.app y.a.a y.a.b)) = some (s.regs.rax.toBitVec.toNat, st') := hmE
    have hng : inGen (.e (NodeE.app y.a.a y.a.b)) = false := rfl
    have hk : y.σ.store.KidsOK (.e (NodeE.app y.a.a y.a.b)) := ⟨hda, hdb⟩
    have hext : y.σ.store.Ext st' := ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern hso hk (show (Node.e (NodeE.app y.a.a y.a.b)).chunk2 = false from rfl) hm'
        (fun w hw => by rw [show ConLecheX86.F2.Prove.F7.cacheWords2 (.e (NodeE.app y.a.a y.a.b)) = [] from rfl] at hw; cases hw) hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, y.x.tv.gen⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hmE⟩,
      ⟨hso', ⟨bvarOK_of_intern2 hso.wf hbv (fun i e => by cases e) hm',
          ConLecheX86.Prove.Store.GenOKx.of_intern2_nonGen hgen hso.wf hng hm',
          ConLecheX86.Prove.Store.PayloadOK2.of_intern_nonGen hpay hso hng hm' hgr⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩, rfl⟩)
    · show StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      first | xentU | exact X86WP.Heap.Entails.of_eq (by ac_rfl)
    · show mkEF2 (NodeE.app y.a.a y.a.b) y.σ = _
      first
      | exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hm', rfl⟩
      | exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hmE, rfl⟩
      | exact ConLecheX86.Link.liftW_ok.mpr
          ⟨st', (ConLecheX86.Model.Store.internC2_fixed (v := .e (NodeE.app y.a.a y.a.b)) (show (Node.e (NodeE.app y.a.a y.a.b)).chunk2 = false from rfl)).trans hm',
            rfl⟩
  · rintro a s ⟨ha, hsp, h14', h15', hdf, hk⟩
    subst ha
    exact (ConLecheX86.Prove.Store.MakerEnds.of_exh hsp h14' h15' hdf hk).1

/-- **The field `app`**: `st_mk_app` on a host that holds the text. -/
theorem app_supply [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∃ nd, nd + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      (ConLecheX86.F2.Prove.Head.mkAppQ (KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  obtain ⟨_, p⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  exact ⟨0, by decide, mkAppQ_of_mkAppCM M V.WL (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p) 0⟩

/-- **The field `mkp`**: `st_mk_proj` on a host that holds the text. -/
theorem mkp_supply [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∃ nd, nd + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      (ConLecheX86.F2.Prove.F7.mkProjK (KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj") := by
  obtain ⟨_, p⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  exact ⟨0, by decide, ConLecheX86.F2.Compose.Bridge.L10M.mkProjK_wholeM M V.WL (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p) 0⟩

end ConLecheX86.F2.Compose.Supply.RunSupplyMk
