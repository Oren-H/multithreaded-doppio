import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Values.SgGatesM
import ConLecheX86.F2.Compose.Values.PinsVICapM
import ConLecheX86.F2.Compose.Supply.DivModAtE
import ConLecheX86.F2.Compose.Supply.ByteOpAt
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F9.Sg.Text
import ConLecheX86.F2.Prove.Env.TestText
import ConLecheX86.F2.Prove.Env.NameTestText
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeROClosed

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (defeqDCR inferDCR)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt outerAt mapAtOf IM IMc)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt armsAt_toIface)
open ConLecheX86.F2.Compose.Values.SgGatesOf
open ConLecheX86.F2.Prove.F9.Sg
open ConLecheX86.Prove.F9.ArmX (kindXC gateXC)

namespace ConLecheX86.F2.Compose.Supply.SgGatesAt

variable [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]

include ro in
/-- The places of the gates' own code. -/
theorem gatePlaces_at : GatePlaces := by
  obtain ⟨_, h1⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_sg_env
  obtain ⟨_, h2⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_sg_gates
  obtain ⟨_, h3⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_decl_gate
  exact ⟨Text.strEnv_at h1, Text.strCertPin_at h2, Text.ofListGate_at h2, Text.declStores_at h3, Text.declGate_at h3,
    HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_nat_shape⟩

include ro in
/-- The places of the loop's chain. -/
theorem loopPlaces_at : LoopPlaces := by
  obtain ⟨_, h1⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_sg_cert
  obtain ⟨_, h2⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_sg_gates
  exact ⟨Text.loop_at h2, Text.try_at h2, Text.guard_at h1, Text.check_at h1, Text.subst_at h1,
    HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_pin_term_guard,
    HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_dm_tp_guard,
    HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_dm_tp_check,
    HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_subst_const0,
    HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_subst_const_all⟩

include ro in
/-- The environment's tests. -/
theorem gateTests_at : GateTests := by
  obtain ⟨_, hb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_byte_env
  obtain ⟨_, hs⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_nat_shape
  obtain ⟨_, hp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find_proj
  obtain ⟨_, hl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lit_shape_ok
  obtain ⟨_, hq⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_pin_eq
  obtain ⟨_, hf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, hi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  obtain ⟨_, hz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_zeroness
  have hef := ConLecheX86.F2.Compose.Supply.RestIMcB.env_find_f2 (ro := ro)
  exact ⟨ConLecheX86.F2.Prove.Env.Tests.nat_lit_ok_meets hb hs hef,
    ConLecheX86.F2.Prove.Env.Tests.str_table_ok_meets hb hp,
    ConLecheX86.F2.Prove.Env.Tests.byte_arr_ok_meets hb hs hl hef
      (ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.pin_eqe_meetsRO_closed_f2 hq),
    ConLecheX86.F2.Prove.Env.Tests.field0_ok_meets hb hp hf hi hz⟩

variable (P : MapAt) (n : Nat)
  (hI : (inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer"))
  (hD : (defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq"))

include ro hI hD in
/-- The contracts of the functions outside the chain. -/
theorem loopCallees_at :
    LoopCallees P.M (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR := by
  obtain ⟨_, hww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Values.F9PinsGeoM.pl_walk_wrap
  exact
    { sca := ConLecheX86.F2.Compose.Supply.DivModAtE.hSCA_closed
      envFind := ConLecheX86.F2.Compose.Supply.RestIMcB.env_find_f2 (ro := ro)
      resolve := ConLecheX86.F2.Compose.Supply.RestIMcB.consts_resolve_crTop_f2 (ro := ro)
      variant := ⟨288, by decide, ConLecheX86.F2.Compose.Supply.RestIMcB.pn_variant_288_f2 (ro := ro)
        (ConLecheX86.F2.Compose.ValuesC16.pins_dump_of ro ConLecheX86.F2.Compose.ValuesC16.pinsParts_c16)⟩
      wrap := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hww
      app := ConLecheX86.F2.Compose.Supply.FnC16.st_mk_app_c16 (ro := ro)
      lam := ConLecheX86.F2.Compose.Supply.FnC16.st_mk_lam_c16 (ro := ro)
      pi := ConLecheX86.F2.Compose.Supply.FnC16.st_mk_pi_c16 (ro := ro)
      letE := ConLecheX86.F2.Compose.Supply.FnC16.st_mk_let_c16 (ro := ro)
      proj := ConLecheX86.F2.Compose.Supply.FnC16.st_mk_proj_c16 (ro := ro)
      fvar := ConLecheX86.F2.Compose.Supply.RestIMcArgsA.st_mk_fvar_c16 (ro := ro)
      infer := hI
      defeq := hD }

include ro hI hD in
/-- **`of_list_gate` at the arms' table of a map.** -/
theorem ofListGate_at : (ofListGateA (armsAt P n)).Meets 0 (Kraken.Labels.label! "of_list_gate") :=
  ofListGate_whole_of (M := P.M) (O := outerAt (P.M.lim2 n) P.M P.Lw) (L := (viewsAt P.M P.Lw P.is n).LR)
    (loopPlaces_at (ro := ro)) (gatePlaces_at (ro := ro)) (loopCallees_at (ro := ro) P n hI hD)
    (gateTests_at (ro := ro)) (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap (P.M.lim2 n) P.M P.Lw)
    (fun i0 => ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap_keep (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR i0)
    (fun i0 W => ConLecheX86.F2.Compose.Values.PinsVICapM.pinsCI_cap (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR i0 W)
    (fun i0 W => ConLecheX86.F2.Compose.Values.PinsVICapM.pinsVI_cap (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR P.is i0 W)

include ro hI hD in
/-- **`of_list_gate` in the form that the definition arm asks for.** -/
theorem ofListCR_at :
    (ConLecheX86.F2.Prove.F9.Arms.ofListCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "of_list_gate") := by
  rw [ConLecheX86.F2.Compose.Supply.ByteOpAt.ofListCR_eq (armsAt P n) (fun _ _ _ _ _ _ => rfl)]
  exact ofListGate_at (ro := ro) P n hI hD

omit [HostOf ConLecheX86.Text.Version29.code ro] in
/-- The two gates of the parts are the string gates' own. -/
theorem gateModel_at : GateModel (armsAt P n) := gateModel_of (fun _ _ => rfl) (fun _ _ => rfl)

include ro hI hD in
/-- **`decl_gate` at the interface of the arms' table of a map.** -/
theorem declGate_at (hK : (kindXC (armsAt P n).toIface none).Meets 0 (Kraken.Labels.label! "decl_kind")) :
    (gateXC (armsAt P n).toIface).Meets 0 (Kraken.Labels.label! "decl_gate") :=
  declGate_whole_of (M := P.M) (O := outerAt (P.M.lim2 n) P.M P.Lw) (L := (viewsAt P.M P.Lw P.is n).LR)
    (loopPlaces_at (ro := ro)) (gatePlaces_at (ro := ro)) (loopCallees_at (ro := ro) P n hI hD)
    (gateTests_at (ro := ro)) (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap (P.M.lim2 n) P.M P.Lw)
    (fun i0 => ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap_keep (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR i0)
    (fun i0 W => ConLecheX86.F2.Compose.Values.PinsVICapM.pinsCI_cap (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR i0 W)
    (fun i0 W => ConLecheX86.F2.Compose.Values.PinsVICapM.pinsVI_cap (P.M.lim2 n) P.M P.Lw
      (viewsAt P.M P.Lw P.is n).LR P.is i0 W)
    (gateModel_at P n) hK

omit P n hI hD in
include ro in
/-- **`decl_gate` at a call's interface**, from `infer`, `defeq` and `decl_kind` at the call. -/
theorem declGate_IMc (a : CallArgs)
    (hI : (inferDCR (armsAt (mapAtOf a) a.b.size)).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqDCR (armsAt (mapAtOf a) a.b.size)).Meets 0 (Kraken.Labels.label! "defeq"))
    (hK : (kindXC (IMc a) none).Meets 0 (Kraken.Labels.label! "decl_kind")) :
    (gateXC (IMc a)).Meets 0 (Kraken.Labels.label! "decl_gate") := by
  have e : (armsAt (mapAtOf a) a.b.size).toIface = IMc a := armsAt_toIface a
  rw [← e] at hK ⊢
  exact declGate_at (ro := ro) (mapAtOf a) a.b.size hI hD hK

end ConLecheX86.F2.Compose.Supply.SgGatesAt
