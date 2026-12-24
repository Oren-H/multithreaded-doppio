import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.MakerKnot (storeStep_of_intern ext_of_intern bvarOK_of_intern2)

namespace ConLecheX86.F2.Compose.Bridge.MakerAppM

variable [XHost]

/-- **The two-child makers**: the native contract `binC mk` of a maker that is M1's second-form intern of
`node f a` (an expression node of a fixed kind that is no bvar node, not in T_GEN, with no cache word) gives the knot
form `rmC (wholeKView L) ⟨HH.regs, resH, nd⟩ (mkEF2 (node a b))` at the whole view, for every stack need `nd`. -/
theorem binK_of_binCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (mk : Store → Handle → Handle → Option (Handle × Store))
    (node : Handle → Handle → NodeE) (hmk : ∀ st f a, mk st f a = st.internE2 (node f a))
    (hbvn : ∀ f a i, Node.e (node f a) ≠ .e (.bvar i)) (hng : ∀ f a, inGen (.e (node f a)) = false)
    (hcw : ∀ f a, ConLecheX86.F2.Prove.F7.cacheWords2 (.e (node f a)) = [])
    (hch : ∀ f a, (Node.e (node f a)).chunk2 = false)
    (hkids : ∀ (st : Store) f a, (st.decodeE f).isSome → (st.decodeE a).isSome → st.KidsOK (.e (node f a)))
    {entry : Int64} (h : (ConLecheX86.F2.Prove.Store.binC mk).Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.rmC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      { regs := ConLecheX86.Prove.F7.HH.regs, res := ConLecheX86.Prove.F7.resH, need := nd }
      (fun x _ _ => mkEF2 (node x.a x.b)) ConLecheX86.Prove.F7.fuelTop).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hla, hlb⟩, hrep, -, -, -, -⟩ := hargs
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
    have hmE : y.σ.store.internE2 (node y.a.a y.a.b) = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [hmk] at hm; exact hm
    have hm' : y.σ.store.intern2 (.e (node y.a.a y.a.b)) = some (s.regs.rax.toBitVec.toNat, st') := hmE
    have hng := hng y.a.a y.a.b
    have hk : y.σ.store.KidsOK (.e (node y.a.a y.a.b)) := hkids _ _ _ hda hdb
    have hext : y.σ.store.Ext st' := ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern hso hk (hch y.a.a y.a.b) hm'
        (fun w hw => by rw [hcw] at hw; cases hw) hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, y.x.tv.gen⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hmE⟩,
      ⟨hso', ⟨bvarOK_of_intern2 hso.wf hbv (hbvn y.a.a y.a.b) hm',
          ConLecheX86.Prove.Store.GenOKx.of_intern2_nonGen hgen hso.wf hng hm',
          ConLecheX86.Prove.Store.PayloadOK2.of_intern_nonGen hpay hso hng hm' hgr⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      first | xentU | exact X86WP.Heap.Entails.of_eq (by ac_rfl)
    · show mkEF2 (node y.a.a y.a.b) y.σ = _
      first
      | exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hm', rfl⟩
      | exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hmE, rfl⟩
      | exact ConLecheX86.Link.liftW_ok.mpr
          ⟨st', (ConLecheX86.Model.Store.internC2_fixed (v := .e (node y.a.a y.a.b)) (hch y.a.a y.a.b)).trans hm',
            rfl⟩
  · rintro a s ⟨ha, hsp, h14', h15', hdf, hk⟩
    subst ha
    exact (ConLecheX86.Prove.Store.MakerEnds.of_exh hsp h14' h15' hdf hk).1

/-- **Bridge (st_mk_app)**: `st_mk_app`'s native contract `mkAppC2` gives its knot form `mkAppK` at the whole
view over the map `M`, for every stack need `nd`. -/
theorem mkAppK_of_mkAppCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkAppK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry :=
  binK_of_binCM M L Store.mkApp2 NodeE.app (fun _ _ _ => rfl) (fun _ _ _ e => by cases e) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) h nd

/-- **Bridge (st_mk_lam)**: `st_mk_lam`'s native contract `mkLamC` gives its knot form `mkLamK` at the whole
view over the map `M`, for every stack need `nd`. -/
theorem mkLamK_of_mkLamCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkLamK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry :=
  binK_of_binCM M L Store.mkLam2 NodeE.lam (fun _ _ _ => rfl) (fun _ _ _ e => by cases e) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) h nd

theorem mkPiK_of_mkPiCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.Infer.mkPiK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry :=
  binK_of_binCM M L Store.mkForallE2 NodeE.forallE (fun _ _ _ => rfl) (fun _ _ _ e => by cases e) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) h nd

end ConLecheX86.F2.Compose.Bridge.MakerAppM
