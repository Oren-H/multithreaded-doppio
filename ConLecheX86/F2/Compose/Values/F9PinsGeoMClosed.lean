import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Values.PinsVICapM
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Compose.Values.F9PinsGeoM
import ConLecheX86.F2.Compose.Values.PinsCIGeoM
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinIfaceR
import ConLecheX86.F2.Compose.Values.F9PinsGeoMText
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer St)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed

variable [XHost]

/-- The cap words are kept across a step that keeps the pins (it keeps the store's capacity). -/
theorem keep_capOuterM (L2 : ConLecheX86.Model.Lim2) (M : LMap) (Lw : Nat) :
    ∀ (S B : BitVec 64) (σ σ' : St L2) (o : (ConLecheX86.F2.Compose.OuterCap.capOuterM (L2 := L2) M Lw).O),
      (ConLecheX86.Model.Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧
        σ'.inl = σ.inl) →
      ∃ o' : (ConLecheX86.F2.Compose.OuterCap.capOuterM (L2 := L2) M Lw).O,
        (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw).grows σ o σ' o' ∧
        ((ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw).cells S B σ o ⊢
          (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw).cells S B σ' o') :=
  fun _ _ _ _ g hr => ⟨g, rfl, ConLecheX86.F2.Compose.OuterCap.capOuterM_cells_ext hr.1.cap⟩

/-- **The outer areas of the views at a map are kept across a step that keeps the pins.** -/
theorem keep_viewsAt (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat) :
    ∀ (S B : BitVec 64) (σ σ' : St (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2)
      (o : (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O.O),
      (ConLecheX86.Model.Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧
        σ'.inl = σ.inl) →
      ∃ o' : (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O.O,
        (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O.grows σ o σ' o' ∧
        ((ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O.cells S B σ o ⊢
          (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O.cells S B σ' o') := by
  intro S B σ σ' o hr
  obtain ⟨o1, g1, e1⟩ :=
    ConLecheX86.F2.Compose.Values.PinsVICapM.keep_same_PO (M.lim2 n) M S B σ σ' o.1 hr
  obtain ⟨o2, g2, e2⟩ := keep_capOuterM (M.lim2 n) M Lw S B σ σ' o.2 hr
  exact ⟨(o1, o2), And.intro g1 g2, sepConj_mono e1 e2⟩

section Closed

open X86WP (XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AArgs AArgsR RecK RecOK RecOKR stO stOR AtDecl AtDeclR reducePinC reducePinCR)
open ConLecheX86.F2.Prove.F9.PinsC (PinsCI PinsCIR natOpXCR defeqDC defeqDCR)
open ConLecheX86.F2.Compose.Values.F9PinsGeoM (AWM)

variable (M : LMap) {L2 : ConLecheX86.Model.Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

theorem natOp_c16_keep {ro : Program} [HostOf ConLecheX86.Text.Version30.code ro]
    (natOp_of : ∀ {A : ArmsIR} (T : Tables2) {k kG kS kS0 : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_certify k → XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS → XInfixAt ConLecheX86.Text.Version30.fn.subst_const0 kS0 →
      (∀ wk V ci, A.K.natOpArmH wk V ci = ConLecheX86.Model.NatPins.natOpArmHF2 A.C V ci ci.cv.name) →
      PinsCIR A T → TablesKeep2 T → (∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us) →
      (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj") →
      ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws A.C → AtDeclR A →
      (∀ x : AArgsR A RecK, RecOKR A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
        ((stOR A x.σ).decodeE v).isSome) →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") →
      (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq") →
      (natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hO : ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (hD : (defeqDCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (natOpXCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  ConLecheX86.F2.Compose.Values.F9PinsGeoM.natOp_c16 M O L (ro := ro) natOp_of
    (fun i0 => ConLecheX86.F2.Compose.Values.PinsCIGeoM.pinsCI_geoM M O L hO i0) hD

/-- **`reduce_pin` at the per-map arms view** (relative to `reducePin_of`, the outer areas' keep and the `defeq`
knot entry). -/
theorem reducePin_c16_keep {ro : Program} [HostOf ConLecheX86.Text.Version30.code ro]
    (reducePin_of : ∀ {A : ArmsIR} (T : Tables2) {k kTG : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.reduce_pin k → XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      TablesKeep2 T → PinsCIR A T → AtDeclR A →
      (∀ wk V ci v, A.K.reducePinH wk V ci v = ConLecheX86.Model.NatPins.checkReducePinHF2 A.C V ci ci.cv.name v) →
      ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws A.C → ConLecheX86.F2.Prove.F9.PinsC.ReducePin.RecFactsR A →
      ConLecheX86.Prove.F9.PinsC.ReducePin.pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches") →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq") →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") →
      (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hO : ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (hD : (defeqDCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (reducePinCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  ConLecheX86.F2.Compose.Values.F9PinsGeoM.reducePin_c16 M O L (ro := ro) reducePin_of
    (fun i0 => ConLecheX86.F2.Compose.Values.PinsCIGeoM.pinsCI_geoM M O L hO i0) hD

end Closed

section At

open X86WP (XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AArgs AArgsR RecK RecOK RecOKR stO stOR AtDecl AtDeclR reducePinC reducePinCR)
open ConLecheX86.F2.Prove.F9.PinsC (PinsCI PinsCIR natOpXCR defeqDC defeqDCR)
open ConLecheX86.F2.Compose.Values.F9PinsGeoM (AWM)

/-- **`nat_op_certify` at the arms table of the views at a map** (relative to `natOp_of` and the `defeq` knot entry
at that table). -/
theorem natOp_at {ro : Program} [HostOf ConLecheX86.Text.Version30.code ro] (M : LMap) {Lw : Nat}
    (hM : M.Is Lw) (n : Nat)
    (natOp_of : ∀ {A : ArmsIR} (T : Tables2) {k kG kS kS0 : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_certify k → XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS → XInfixAt ConLecheX86.Text.Version30.fn.subst_const0 kS0 →
      (∀ wk V ci, A.K.natOpArmH wk V ci = ConLecheX86.Model.NatPins.natOpArmHF2 A.C V ci ci.cv.name) →
      PinsCIR A T → TablesKeep2 T → (∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us) →
      (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj") →
      ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws A.C → AtDeclR A →
      (∀ x : AArgsR A RecK, RecOKR A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
        ((stOR A x.σ).decodeE v).isSome) →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") →
      (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq") →
      (natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hD : (defeqDCR (AWM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O
      (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (natOpXCR (AWM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O
      (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR)).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  natOp_c16_keep M _ _ (ro := ro) natOp_of (keep_viewsAt M hM n) hD

/-- **`reduce_pin` at the arms table of the views at a map** (relative to `reducePin_of` and the `defeq` knot entry
at that table). -/
theorem reducePin_at {ro : Program} [HostOf ConLecheX86.Text.Version30.code ro] (M : LMap) {Lw : Nat}
    (hM : M.Is Lw) (n : Nat)
    (reducePin_of : ∀ {A : ArmsIR} (T : Tables2) {k kTG : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.reduce_pin k → XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      TablesKeep2 T → PinsCIR A T → AtDeclR A →
      (∀ wk V ci v, A.K.reducePinH wk V ci v = ConLecheX86.Model.NatPins.checkReducePinHF2 A.C V ci ci.cv.name v) →
      ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws A.C → ConLecheX86.F2.Prove.F9.PinsC.ReducePin.RecFactsR A →
      ConLecheX86.Prove.F9.PinsC.ReducePin.pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches") →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve") →
      (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq") →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") →
      (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hD : (defeqDCR (AWM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O
      (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (reducePinCR (AWM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O
      (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR)).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  reducePin_c16_keep M _ _ (ro := ro) reducePin_of (keep_viewsAt M hM n) hD

end At

end ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
