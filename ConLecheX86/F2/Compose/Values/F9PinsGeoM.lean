import ConLecheX86Text.Version14
import ConLecheX86.Carry.Tie
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Values.PinsCIGeo
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Values.ArmsGeoM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Prove.F9.PinsC.PinMatches
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Compose.Bridge.ScaHyps
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.Prove.F9.PinsC.PinMatchesLend
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR
import ConLecheX86.Hand.F2.Compose.Values.PartRecFactsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinIfaceR

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Values.F9PinsGeoM

section Placed

set_option maxRecDepth 100000 in
theorem pl_env_find : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_find]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem pl_lps_eq : ConLecheX86.Text.F2.fn.lps_eq <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.lps_eq]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem pl_consts_resolve : ConLecheX86.Text.Version14.fn.consts_resolve <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem pl_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.walk_wrap]
  delta ConLecheX86.Text.Version14.code
  infix_tree

end Placed

variable [X86WP.XHost]

/-- **The one tables view keeps**: the geometry conjunct of `wTg i0` reads the tables' image only, which the makers do not change, and the hot makers' nodes are no names (`dwT_keep`). -/
theorem keep_TGM (i0 : StoreTImg) : TablesKeep2 (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0) :=
  have hk := ConLecheX86.F2.Compose.Bridge.wTg_keep i0
  show TablesKeep2 (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) from
  { app := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
      ⟨hk.app hmk hok hok' hgr hv.1,
        ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.app f a)) hv.2 hok hmk hgr
          (Or.inl fun _ h => by cases h)⟩
    lam := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
      ⟨hk.lam hmk hok hok' hgr hv.1,
        ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.lam f a)) hv.2 hok hmk hgr
          (Or.inl fun _ h => by cases h)⟩
    pi := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
      ⟨hk.pi hmk hok hok' hgr hv.1,
        ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.forallE f a)) hv.2 hok hmk hgr
          (Or.inl fun _ h => by cases h)⟩ }

/-- **`st_mk_proj` at the pins' one tables view**, from its native contract: the projection arm of `subst_const0`
calls it (con-leche at the pin renames inside projections). -/
theorem projVC_TGM (i0 : StoreTImg)
    (hProj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0)).Meets 0
      (Kraken.Labels.label! "st_mk_proj") :=
  ConLecheX86.F2.Compose.Bridge.mkVC_dw (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.ScaHyps.proj_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0) hProj 0)

noncomputable abbrev AWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
    {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) :=
  ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L

theorem consts_resolve_c16 {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] :
    ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve") := by
  obtain ⟨_, hcr⟩ := HostOf.placed (ro := ro) pl_consts_resolve
  obtain ⟨_, hef⟩ := HostOf.placed (ro := ro) pl_env_find
  obtain ⟨_, hww⟩ := HostOf.placed (ro := ro) pl_walk_wrap
  exact ConLecheX86.F2.Prove.F9.Cr.consts_resolve_meets_text hcr hef
    (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro))
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hww)

/-! ## Over the per-map restriction -/

section GeoM

open X86WP (XInfixAt)
open ConLeche ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AArgs AArgsR RecK RecOK RecOKR stO stOR AtDecl AtDeclR reducePinC reducePinCR)
open ConLecheX86.F2.Prove.F9.PinsC (PinsCI PinsCIR natOpXC natOpXCR defeqDC defeqDCR)

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
  (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

/-- It restricted to the geometry `i0`. -/
noncomputable abbrev AGM (i0 : StoreTImg) : ArmsIR := ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0

theorem laws_AGM (i0 : StoreTImg) : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws (AGM M O L i0).C :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem atDecl_AGM (i0 : StoreTImg) : AtDeclR (AGM M O L i0) := fun _ _ => rfl

/-- **`nat_op_certify` at the per-map arms view**, RELATIVE TO `natOp_of`. -/
theorem natOp_geoWM
    (natOp_of : ∀ {A : ArmsIR} (T : Tables2) {k kG kS kS0 : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_certify k → XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS → XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0 →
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
    {k kG kS kS0 : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_op_certify k)
    (hkG : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG)
    (hkS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS)
    (hkS0 : XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0)
    (hP : ∀ i0, PinsCIR (AGM M O L i0) (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0))
    (hVal : ∀ x : AArgsR (AWM M O L) RecK, RecOKR (AWM M O L) x.d x.σ x.a → ∀ cv v hh,
      x.a.r = .defnDecl cv v hh → ((stOR (AWM M O L) x.σ).decodeE v).isSome)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hProj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hD : (defeqDCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (natOpXCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  ConLecheX86.F2.Compose.Values.ArmsGeoM.natOp_geo M O L fun i0 =>
    natOp_of (A := AGM M O L i0) (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0) hk hkG hkS hkS0
      (fun _ _ _ => rfl) (hP i0) (keep_TGM i0) (fun _ _ _ h => h.2) (projVC_TGM i0 hProj) (laws_AGM M O L i0)
      (atDecl_AGM M O L i0) (fun x h => hVal (ConLecheX86.F2.Compose.Values.ArmsGeo.ofRR _ _ _ x) h) hEF hM
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.defeqDC_geo M O L i0 hD)

/-- **`reduce_pin` at the per-map arms view**, RELATIVE TO `reducePin_of`. -/
theorem reducePin_geoWM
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
    {k kTG kPM : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.reduce_pin k)
    (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
    (hkPM : XInfixAt ConLecheX86.Text.F2.fn.pin_matches kPM)
    (hP : ∀ i0, PinsCIR (AGM M O L i0) (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0))
    (hvalE : ∀ (d : ConLecheX86.Prove.F1.Decl.DeclImg) (σ : DS (AWM M O L).C) (k : Nat) (cv : CValH)
      (v : Handle), RecOKR (AWM M O L) d σ ⟨k, .opaqueDecl cv v⟩ → ((stOR (AWM M O L) σ).decodeE v).isSome)
    (hLPS : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCR : ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hD : (defeqDCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "defeq"))
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (reducePinCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  ConLecheX86.F2.Compose.Values.ArmsGeoM.reducePin_geo M O L fun i0 =>
    reducePin_of (A := AGM M O L i0) (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0) hk hkTG
      (keep_TGM i0) (hP i0) (atDecl_AGM M O L i0) (fun _ _ _ _ => rfl)
      (laws_AGM M O L i0) ⟨fun d σ k cv v h => hvalE d σ k cv v h, fun _ _ _ _ hg => hg.1⟩
      (ConLecheX86.Prove.F9.PinsC.ReducePin.pinMatchesOC_of
        (ConLecheX86.F2.Prove.F9.PinsC.PinMatches.pin_matches_meets hkPM hLPS)) hEF hCR
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.defeqDC_geo M O L i0 hD) hM

theorem natOp_c16 {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (natOp_of : ∀ {A : ArmsIR} (T : Tables2) {k kG kS kS0 : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_certify k → XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS → XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0 →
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
    (hP : ∀ i0, PinsCIR (AGM M O L i0) (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0))
    (hD : (defeqDCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (natOpXCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "nat_op_certify") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_nat_op_certify
  obtain ⟨_, hkG⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_nat_op_guard
  obtain ⟨_, hkS⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_nat_shape
  obtain ⟨_, hkS0⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_subst_const0
  obtain ⟨_, hkEF⟩ := HostOf.placed (ro := ro) pl_env_find
  obtain ⟨_, hkM⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkPj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  refine natOp_geoWM M O L natOp_of hk hkG hkS hkS0 hP ?_
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hkEF)
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkM)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkPj) hD
  intro x h cv v hh he
  have hlive := h.2.2.2
  rw [he] at hlive
  exact hlive.2.2

theorem reducePin_c16 {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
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
    (hP : ∀ i0, PinsCIR (AGM M O L i0) (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0))
    (hD : (defeqDCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (reducePinCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "reduce_pin") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_reduce_pin
  obtain ⟨_, hkTG⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_pin_term_guard
  obtain ⟨_, hkPM⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_pin_matches
  obtain ⟨_, hkL⟩ := HostOf.placed (ro := ro) pl_lps_eq
  obtain ⟨_, hkEF⟩ := HostOf.placed (ro := ro) pl_env_find
  obtain ⟨_, hkM⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  exact reducePin_geoWM M O L reducePin_of hk hkTG hkPM hP
    (ConLecheX86.F2.Compose.Values.PartRecFacts.valE_of_recOKR (AWM M O L))
    (ConLecheX86.F2.Prove.F9.LpsEq.lps_eq_meets_f2 hkL) (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hkEF)
    (consts_resolve_c16 (ro := ro)) hD (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkM)

end GeoM

end ConLecheX86.F2.Compose.Values.F9PinsGeoM
