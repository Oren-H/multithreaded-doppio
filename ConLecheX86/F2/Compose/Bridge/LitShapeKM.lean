import ConLecheX86Text.Version14
import ConLecheX86.Compose.Bridge.LitShapeK
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Prove.F11.G4.LsDecNs
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.F2.Compose.Bridge.LitShapeK
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.PinViewWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeROClosed
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F11
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)
open ConLecheX86.Compose.Bridge.LitShapeK (pre_ent post_ent resB_toNat)
open ConLecheX86.F2.Compose.Bridge.LitShapeK (LsTop lsTop)
open ConLecheX86.F2.Compose.Bridge.PinViewWholeM (pinArgsM pinFrameM kcells_splitM pacc_of_kaccM okv_of_krepM
  prep_of_krepM)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.LitShapeKM

variable [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-! ## `hovl` at the map -/

/-- **`hovl` at the whole view over the map** (`LitShapeK.hovl_whole`): every overlay entry of the view decodes,
the environment part of `KRep`, which the map leaves untouched. -/
theorem hovl_wholeM :
    ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        ∀ c ∈ fe.ovl, (σ.store.decCI c).isSome = true :=
  fun _ _ _ hk => (hk.2.2.1 : ConLecheX86.F2.Prove.F7.EnvOKW _ _ _ _).ovlDec

/-! ## The lift -/

theorem litShapeK_of_RCM (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} {entry : Int64}
    (hnd : 32 ≤ nd)
    (hovl : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        ∀ c ∈ fe.ovl, (σ.store.decCI c).isSome = true)
    (hTop : LsTop T)
    (h : ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.litShapeRC.Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.litShapeK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hregs, hrep, _, hφ, hslack, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  obtain ⟨env, hokv⟩ := okv_of_krepM M L hrep (hovl _ _ _ hrep)
  have hregs' : ConLecheX86.Prove.F11.G4.LsA.regs y.σ y.a t.noMem := hregs
  obtain ⟨hdi, hsi, hdx, hn, hty, _⟩ := hregs'
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.F11.G4.LsDecNs.decCV_of_lsA hregs hwf
  have hH : ConLecheX86.Prove.View.HOKW y.fe y.σ.store y.x.hs := hrep.2.2.2.1
  have hans : ∀ s : MachineData, (∃ b, litShapeOkH y.σ.store ⟨y.a.n, y.a.lps, y.a.ty⟩ = some b ∧
      ConLecheX86.Prove.F9.PinsB.resB b s) →
      ConLecheX86.F2.Prove.F11.G4.lsRes
        ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ y.a y.σ s := by
    intro s hres
    obtain ⟨b, hb, hr⟩ := hres
    rw [ConLecheX86.Link.litShapeOkH_eq hv, Option.some.injEq] at hb
    have hr' := resB_toNat hr
    cases b with
    | false => exact Or.inl (by simpa using hr')
    | true =>
      exact Or.inr ⟨by simpa using hr', hTop hwf hH (Store.Ext.refl _) hv hb⟩
  refine ⟨⟨pinArgsM M L y.S y.B y.σ.store y.fe env y.x y.φ y.lim y.lo,
    ⟨y.a.lA, ⟨y.a.n, y.a.lps, y.a.ty⟩⟩⟩,
    pinFrameM M L y.S y.B y.x y.e, ?_, ?_, ?_, ?_, ?_, fun _ _ h => h⟩
  ·
    exact pre_ent (kcells_splitM M L y.S y.B y.lim y.lo y.φ y.e y.σ.store y.fe env y.x)
  ·
    refine ⟨h14, h15, ⟨hdi, hsi, hdx, ConLecheX86.F2.Prove.F1.Apply.lt32_of_decodeN hrep.1 hn,
      ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hty, v, hv⟩, prep_of_krepM M L hrep hokv hφ hslack, ?_⟩
    show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
    have : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    omega
  ·
    exact ⟨pacc_of_kaccM M L hka, trivial, harea⟩
  ·
    intro s hr
    show (∃∗ f' : Nat, ⌜f' ≤ y.φ⌝ ∗ _) ∗ _ ⊢ _
    simp only [sepExists_sepConj]
    refine sepExists_elim fun f' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hf' => ?_
    refine Entails.sepExists_right y.a (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right f' ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨rfl, hans s hr, hrep,
      ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hf', fun _ _ _ => rfl⟩)
    exact post_ent (kcells_splitM M L y.S y.B y.lim y.lo f' y.e y.σ.store y.fe env y.x)
  ·
    exact fun _ _ => trivial

theorem lit_shape_ok_meetsKM (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 32 ≤ nd)
    (hovl : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        ∀ c ∈ fe.ovl, (σ.store.decCI c).isSome = true)
    (hTop : LsTop T) {k k_pin_eq : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lit_shape_ok k)
    (h_pin_eq : XInfixAt ConLecheX86.Text.F2.fn.pin_eq k_pin_eq) :
    (ConLecheX86.F2.Prove.F11.G4.litShapeK T nd).Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  litShapeK_of_RCM M L T hV hnd hovl hTop
    (ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.lit_shape_ok_meetsRO_closed_f2 hk h_pin_eq)

theorem lit_shape_ok_meetsKM_top (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 32 ≤ nd)
    (hovl : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        ∀ c ∈ fe.ovl, (σ.store.decCI c).isSome = true)
    {k k_pin_eq : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lit_shape_ok k)
    (h_pin_eq : XInfixAt ConLecheX86.Text.F2.fn.pin_eq k_pin_eq) :
    (ConLecheX86.F2.Prove.F11.G4.litShapeK T nd).Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  lit_shape_ok_meetsKM M L T hV hnd hovl (lsTop T) hk h_pin_eq

theorem lit_shape_ok_meetsKM_closed (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    (hnd : 32 ≤ nd) {k k_pin_eq : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lit_shape_ok k)
    (h_pin_eq : XInfixAt ConLecheX86.Text.F2.fn.pin_eq k_pin_eq) :
    (ConLecheX86.F2.Prove.F11.G4.litShapeK T nd).Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  lit_shape_ok_meetsKM_top M L T hV hnd (hovl_wholeM M L) hk h_pin_eq

end ConLecheX86.F2.Compose.Bridge.LitShapeKM

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
