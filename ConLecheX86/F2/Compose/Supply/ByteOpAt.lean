import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpText
import ConLecheX86.F2.Prove.F9.Sg.GatesIface
import ConLecheX86.F2.Prove.F9.PinsC.ByteEnvMeets
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeROClosed
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText
import ConLecheX86.F2.Prove.F9.PinsC.ByteEnvMeetsText
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9PinsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR AArgsR RecK byteOpCR ofListCR AtDeclR)
open ConLecheX86.F2.Prove.F9.PinsC (PinsCIR defeqDCR substConst0C natLitC byteArrC byteTowerC litNameC)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLawsR DG)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_family)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLoR toRR)
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM GeoAtM geoAt_growsM geo_allM TG)
open ConLecheX86.F2.Compose.Values.F9PinsGeoM (AWM AGM keep_TGM laws_AGM atDecl_AGM)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.ByteOpAt

set_option maxRecDepth 100000 in
/-- The routine's place in the text. -/
theorem pl_byte_op_certify : ConLecheX86.Text.Version37.fn.byte_op_certify <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  infix_tree

variable [XHost]

section Restrict

variable (A : ArmsIR) {ι : Type} (Gk : ι → A.G → Prop)
  (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g') (hall : ∀ g, ∃ i, Gk i g)

include hall in
/-- **`byte_op_certify` at `A`** from its values at every restriction. -/
theorem byteOp_restrict {d : Nat} {e : Int64}
    (h : ∀ i, (byteOpCR (restrictLoR A (Gk i) (hk i)) A.K.byteOpArmH).Meets d e) :
    (byteOpCR A A.K.byteOpArmH).Meets d e :=
  meets_of_family (fun i => byteOpCR (restrictLoR A (Gk i) (hk i)) A.K.byteOpArmH) (fun i => toRR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

end Restrict

section Whole

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (O : Outer L2)
  {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **`byte_op_certify` at the composition's view** from its values at every geometry of the store's tables. -/
theorem byteOp_geo {d : Nat} {e : Int64}
    (h : ∀ i0, (byteOpCR (armsGeoM M O L i0) (armsGeoM M O L i0).K.byteOpArmH).Meets d e) :
    (byteOpCR (AWM M O L) (AWM M O L).K.byteOpArmH).Meets d e :=
  byteOp_restrict (AWM M O L) (GeoAtM M O L) (geoAt_growsM M O L) (geo_allM M O L) h

/-- **`byte_op_certify` at the composition's view**, its callees' contracts at every view of the store's tables. -/
theorem byteOp_geoWM {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.byte_op_certify k)
    (hP : ∀ i0, PinsCIR (AGM M O L i0) (TG i0))
    (hBA : ∀ i0, (byteArrC (TG i0)).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
    (hNL : ∀ i0, (natLitC (TG i0)).Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
    (hLN : ∀ i0, (litNameC (TG i0)).Meets 0 (Kraken.Labels.label! "lit_name_ok"))
    (hTW : ∀ i0, (byteTowerC (TG i0)).Meets 0 (Kraken.Labels.label! "byte_tower_ok"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hS : ∀ i0, (substConst0C (TG i0)).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDCR (AWM M O L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (byteOpCR (AWM M O L) (AWM M O L).K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify") :=
  byteOp_geo M O L fun i0 =>
    ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify.byte_op_certify_meets (AGM M O L i0) (TG i0) hk (fun _ _ _ => rfl) (hP i0)
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.laws_no (laws_AGM M O L i0))
      (ConLecheX86.F2.Prove.F9.Arms.fvLift_of_atDeclR (A := AGM M O L i0) (atDecl_AGM M O L i0))
      (hBA i0) (hNL i0) (hLN i0) (hTW i0) hEF (hS i0)
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.defeqDC_geo M O L i0 hD)

end Whole

/-- **`byte_op_certify` at the arms' table of a map, for a host that holds the text.** -/
theorem byteOp_at {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (P : MapAt) (n : Nat)
    (hBA : ∀ i0, (byteArrC (TG i0)).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
    (hNL : ∀ i0, (natLitC (TG i0)).Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
    (hLN : ∀ i0, (litNameC (TG i0)).Meets 0 (Kraken.Labels.label! "lit_name_ok"))
    (hTW : ∀ i0, (byteTowerC (TG i0)).Meets 0 (Kraken.Labels.label! "byte_tower_ok"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hS : ∀ i0, (substConst0C (TG i0)).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (byteOpCR (armsAt P n) (armsAt P n).K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) pl_byte_op_certify
  exact byteOp_geoWM P.M _ _ hk
    (fun i0 => ConLecheX86.F2.Compose.Values.PinsCIGeoM.pinsCI_geoM P.M _ _
      (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n) i0)
    hBA hNL hLN hTW hEF hS hD

/-! ## The callees at a host of the text -/

section Host

variable {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]

include ro in
/-- `env_find` at a host of the text. -/
theorem env_find_host : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, he⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Values.F9PinsGeoM.pl_env_find
  exact ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he

include ro in
/-- `pin_eqe`, the list read-only, at a host of the text. -/
theorem pin_eqe_host : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe") := by
  obtain ⟨_, he⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_pin_eq
  exact ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.pin_eqe_meetsRO_closed_f2 he

include ro in
/-- `nat_lit_ok` at a host of the text, over any view of the store's tables. -/
theorem nat_lit_host (T : Tables2) : (natLitC T).Meets 0 (Kraken.Labels.label! "nat_lit_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_byte_env
  obtain ⟨_, hs⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_nat_shape
  exact ConLecheX86.F2.Prove.F9.PinsC.nat_lit_ok_check T hk hs (env_find_host (ro := ro))

include ro in
/-- `lit_name_ok` at a host of the text, over any view of the store's tables. -/
theorem lit_name_host (T : Tables2) : (litNameC T).Meets 0 (Kraken.Labels.label! "lit_name_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_byte_env
  obtain ⟨_, hl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lit_shape_ok
  exact ConLecheX86.F2.Prove.F9.PinsC.lit_name_ok_check T hk hl (env_find_host (ro := ro)) (pin_eqe_host (ro := ro))

include ro in
/-- `byte_arr_ok` at a host of the text, over any view of the store's tables. -/
theorem byte_arr_host (T : Tables2) : (byteArrC T).Meets 0 (Kraken.Labels.label! "byte_arr_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_byte_env
  obtain ⟨_, hs⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_nat_shape
  obtain ⟨_, hl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lit_shape_ok
  exact ConLecheX86.F2.Prove.F9.PinsC.byte_arr_ok_check T hk hs hl (env_find_host (ro := ro)) (pin_eqe_host (ro := ro))

include ro in
/-- `byte_tower_ok` at a host of the text, over any view of the store's tables. -/
theorem byte_tower_host (T : Tables2) : (byteTowerC T).Meets 0 (Kraken.Labels.label! "byte_tower_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_byte_env
  obtain ⟨_, hp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find_proj
  obtain ⟨_, he⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, hi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  obtain ⟨_, hz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_zeroness
  exact ConLecheX86.F2.Prove.F9.PinsC.byte_tower_ok_check T hk hp he hi hz

include ro in
/-- `subst_const0` at a host of the text, at every view of the store's tables. -/
theorem subst_const0_host (i0 : StoreTImg) :
    (substConst0C (TG i0)).Meets 0 (Kraken.Labels.label! "subst_const0") := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9PinsC1_subst_const0
  obtain ⟨_, hkM⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkPj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  exact ConLecheX86.F2.Compose.Values.F9Pins.C16.substConst0_val (TG i0) hk
    (ConLecheX86.F2.Compose.Values.F9PinsGeoM.keep_TGM i0) (fun _ _ _ h => h.2)
    (ConLecheX86.F2.Compose.Values.F9PinsGeoM.projVC_TGM i0
      (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkPj))
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkM)

include ro in
/-- **`byte_op_certify` at the arms' table of a map**, for a host that holds the text, from the entry `defeq` of the
knot. -/
theorem byteOp_at_host (P : MapAt) (n : Nat)
    (hD : (defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (byteOpCR (armsAt P n) (armsAt P n).K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify") :=
  byteOp_at (ro := ro) P n (fun i0 => byte_arr_host (ro := ro) (TG i0)) (fun i0 => nat_lit_host (ro := ro) (TG i0))
    (fun i0 => lit_name_host (ro := ro) (TG i0)) (fun i0 => byte_tower_host (ro := ro) (TG i0))
    (env_find_host (ro := ro)) (subst_const0_host (ro := ro)) hD

end Host

/-! ## `of_list_gate` -/

theorem ofListCR_eq (A : ArmsIR)
    (hG : ∀ pins pst inl wk V ci, A.K.ofListGateH pins pst inl wk V ci =
      ConLecheX86.Model.StrGate.ofListGateHF2 A.C pins pst inl V ci ci.cv.name) :
    ofListCR A = ConLecheX86.F2.Prove.F9.Sg.ofListGateA A := by
  have hm : ConLecheX86.F2.Prove.F9.Arms.ofListMR A = ConLecheX86.F2.Prove.F9.Sg.ofListM A := by
    funext x
    unfold ConLecheX86.F2.Prove.F9.Arms.ofListMR ConLecheX86.F2.Prove.F9.Sg.ofListM
    cases ConLecheX86.F2.Prove.F9.Arms.defnCI x.a.r with
    | none => rfl
    | some ci => simp only [hG]
  unfold ConLecheX86.F2.Prove.F9.Arms.ofListCR ConLecheX86.F2.Prove.F9.Sg.ofListGateA
  rw [hm]
  rfl

end ConLecheX86.F2.Compose.Supply.ByteOpAt
