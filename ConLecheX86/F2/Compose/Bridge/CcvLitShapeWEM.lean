import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Bridge.PinViewWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeROClosed
import ConLecheX86.F2.Prove.F9.ArmsBridgeAx
import ConLecheX86.F2.Compose.Bridge.CcvLitShape107
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Model.Store
  ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge.CcvLitShape107 (meets_refine_res_any blk_copy_lps pre_ent post_ent ex_any pure_any)
open Std Std.ExtHashMap

namespace ConLecheX86.F2.Compose.Bridge.CcvLitShapeWEM

variable [XHost]

/-- **`lit_shape_ok` at the env-keeping F11 tier instance from `litShapeRC`**, at every tier on the map's whole
view, every cold-check instance `K` whose `litShapeOkH` is M4a's (`hK`, the consumer's), every `hlb`, facts and arena
size `cap`. -/
theorem litShapeWE_of_RCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (K : ColdI T.core)
    (hlb : Store → Handle → Bool) (hf : ConLecheX86.F2.Prove.F11.CcvFactsR T K hlb) (cap : Nat)
    (hK : ∀ st wk cv, K.litShapeOkH st wk cv = litShapeOkH st cv) {entry : Int64}
    (h : ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.litShapeRC.Meets 0 entry) :
    (ConLecheX86.F2.Prove.F9.Arms.CcvI.litShapeW (T.toCcvE K hlb hf cap)).Meets 0 entry := by
  obtain ⟨V, Kk, I, I_eq, cn⟩ := T
  subst hV
  refine meets_refine_res_any h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hrdx, hLps, ⟨hnl, htl⟩, hdec⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨_, _, hbacc⟩, harea⟩ := hacc
  have hsat' : m ⊨ (⌜ConLecheX86.F2.Prove.F11.CcvQ ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩
      y.S y.B y.d y.σ.core y.g.1⌝ ∗
      ConLecheX86.F2.Prove.F11.CcvCells ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩
        y.S y.B y.d y.g.1) ∗
      (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) := by
    rw [← sepConj_assoc]
    exact hsat
  obtain ⟨hrep, hkacc, hφ, hroomOK, hroomAcc, hrt0⟩ := ConLecheX86.Prove.F11.sat_pure hsat'
  have hwf : y.σ.core.store.WF := hrep.1.wf
  obtain ⟨env, hokv⟩ := ConLecheX86.F2.Compose.Bridge.PinViewWholeM.okv_of_krepM' M L hrep
  have hn32 : y.a.cv.name < 2 ^ 32 := (hf.hdr _ _ _ _ hrep hnl.1.1).1
  have ht32 : y.a.cv.type < 2 ^ 32 := (hf.hdr _ _ _ _ hrep htl.1.1).1
  obtain ⟨w, hw⟩ := hnl.2
  have hnd : (y.σ.core.store.decodeN y.a.cv.name).isSome :=
    ConLecheX86.Link.decodeN_isSome_of_view hwf (ConLecheX86.Link.viewN_of_node hw)
  obtain ⟨v, hv⟩ := ConLecheX86.F2.Prove.F9.Arms.BridgeAx.decCV_some hnd hdec htl.2
  refine ⟨⟨ConLecheX86.F2.Compose.Bridge.PinViewWholeM.pinArgsM M L y.S y.B y.σ.core.store y.g.1.fe env y.g.1.x
      y.g.1.φ y.g.1.lim y.lo, ⟨y.a.L, y.a.cv⟩⟩,
    ConLecheX86.F2.Compose.Bridge.PinViewWholeM.pinFrameM M L y.S y.B y.g.1.x false ∗
      ConLecheX86.Prove.F11.IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗ y.d.b.cells ∗
      memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat) ∗ anyHeap, ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he⟩
  ·
    show (⌜ConLecheX86.F2.Prove.F11.CcvQ ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩
        y.S y.B y.d y.σ.core y.g.1⌝ ∗
        ConLecheX86.F2.Prove.F11.CcvCells ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩
          y.S y.B y.d y.g.1) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    refine entails_trans ConLecheX86.Prove.F11.ent_pure_drop ?_
    unfold ConLecheX86.F2.Prove.F11.CcvCells
    exact pre_ent (ConLecheX86.F2.Compose.Bridge.PinViewWholeM.kcells_splitM M L y.S y.B y.g.1.lim y.lo y.g.1.φ false
      y.σ.core.store y.g.1.fe env y.g.1.x) (blk_copy_lps hLps.1 hLps.2 hbacc)
  ·
    refine ⟨h14, h15, ⟨hrdi, hrsi, hrdx, hn32, ht32, v, hv⟩,
      ConLecheX86.F2.Compose.Bridge.PinViewWholeM.prep_of_krepM M L hrep hokv hφ hlo, ?_⟩
    show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
    have h2 : y.lo.toNat + ConLecheX86.F2.Prove.F9.Arms.calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    unfold ConLecheX86.F2.Prove.F9.Arms.calleeNeed at h2
    omega
  ·
    exact ⟨ConLecheX86.F2.Compose.Bridge.PinViewWholeM.pacc_of_kaccM M L hkacc, trivial, harea⟩
  ·
    intro s hr
    obtain ⟨b, hb, hrb⟩ := hr
    have hb' : litShapeOkH y.σ.core.store y.a.cv = some b := hb
    show (∃∗ f' : Nat, ⌜f' ≤ y.g.1.φ⌝ ∗ _) ∗ _ ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun f' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hf' => ?_
    let g' : ConLecheX86.F2.Prove.F11.CcvGT ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩ :=
      ⟨⟨y.g.1.fe, y.g.1.x, f', y.g.1.lim, y.g.1.rt⟩, y.g.2⟩
    have hmodel : ConLecheX86.F2.Prove.F9.Arms.pureChk (K.litShapeOkH y.σ.core.store y.g.1.fe.wk y.a.cv) y.σ =
        .ok (b, y.σ) := by
      rw [hK, hb'] <;> rfl
    have hQ' : ConLecheX86.F2.Prove.F11.CcvQ ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩
        y.S y.B y.d y.σ.core g'.1 :=
      ⟨hrep, hkacc, Nat.le_trans hf' hφ, hroomOK, hroomAcc, hrt0⟩
    refine ex_any b ?_
    refine ex_any (y.σ, g') ?_
    refine pure_any ?_ ?_
    · have hres : ConLecheX86.F2.Prove.F9.Arms.resZ b y.σ s :=
        ConLecheX86.F2.Prove.F9.Arms.BridgeAx.resZ_of_resB hrb
      exact ⟨hmodel, hres, ⟨Store.Ext.refl _, ConLecheX86.F2.Prove.F11.IGeom.refl _ _, hf',
        ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, rfl, rfl, id⟩, rfl⟩
    show _ ⊢ ((⌜ConLecheX86.F2.Prove.F11.CcvQ ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩
        y.S y.B y.d y.σ.core g'.1⌝ ∗
        ConLecheX86.F2.Prove.F11.CcvCells ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kk, I, I_eq, cn⟩
          y.S y.B y.d g'.1) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ anyHeap
    refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (SepProp.pure_intro hQ')))
    unfold ConLecheX86.F2.Prove.F11.CcvCells
    exact post_ent (ConLecheX86.F2.Compose.Bridge.PinViewWholeM.kcells_splitM M L y.S y.B y.g.1.lim y.lo f' false
      y.σ.core.store y.g.1.fe env y.g.1.x)

theorem lit_shape_ok_meetsWEM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (K : ColdI T.core)
    (hlb : Store → Handle → Bool) (hf : ConLecheX86.F2.Prove.F11.CcvFactsR T K hlb)
    (hK : ∀ st wk cv, K.litShapeOkH st wk cv = litShapeOkH st cv) {k k_pin_eq : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.lit_shape_ok k)
    (h_pin_eq : XInfixAt ConLecheX86.Text.Version26.fn.pin_eq k_pin_eq) :
    ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.litShapeW (T.toCcvE K hlb hf cap)).Meets 0
      (Kraken.Labels.label! "lit_shape_ok") :=
  fun cap => litShapeWE_of_RCM M L T hV K hlb hf cap hK
    (ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.lit_shape_ok_meetsRO_closed_f2 hk h_pin_eq)

end ConLecheX86.F2.Compose.Bridge.CcvLitShapeWEM
