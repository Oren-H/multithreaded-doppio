import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Values.HpaPluggedB
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Meets
import ConLecheX86.F2.Prove.F1.PgLineText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.F2.Compose.Values.RnCalls

/-- The composition's tables at the call's store image `i0`. -/
local notation "VB[" M ", " i0 "]" =>
  ConLecheX86.F2.Prove.F10.FrMainC16.frV
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0))

local notation "TB[" M ", " i0 "]" =>
  ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)

/-- **`pg_line`'s read and `pg_apply` from the seventeen line appliers**; the readers, `pa_decl` and `pa_ind` are met here,
from their places. -/
theorem calls_strong [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    {dg : Nat} (hdf : dg + 120 < 2 ^ 64) (hlow : 256 ≤ dg)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (happ : ∀ i0, (ConLecheX86.F2.Prove.F1.PaApp.paAppCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_app"))
    (hpi : ∀ i0, (ConLecheX86.F2.Prove.F1.PaPi.paPiCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_pi"))
    (hlam : ∀ i0, (ConLecheX86.F2.Prove.F1.PaLam.paLamCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_lam"))
    (hconst : ∀ i0, (ConLecheX86.F2.Prove.F1.PaConst.paConstCT VB[M, i0]).Meets (dg + 32)
      (Kraken.Labels.label! "pa_const"))
    (hnstr : ∀ i0, (ConLecheX86.F2.Prove.F1.PaNStr.paNStrCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_nstr"))
    (hnnum : ∀ i0, (ConLecheX86.F2.Prove.F1.PaNNum.paNNumCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : ∀ i0, (ConLecheX86.F2.Prove.F1.PaLSucc.paLSuccCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : ∀ i0, (ConLecheX86.F2.Prove.F1.PaLMax.paLMaxCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_lmax"))
    (hlimax : ∀ i0, (ConLecheX86.F2.Prove.F1.PaLIMax.paLIMaxCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_limax"))
    (hlparam : ∀ i0, (ConLecheX86.F2.Prove.F1.PaLParam.paLParamCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_lparam"))
    (hbvar : ∀ i0, (ConLecheX86.F2.Prove.F1.PaBVar.paBVarCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_bvar"))
    (hsort : ∀ i0, (ConLecheX86.F2.Prove.F1.PaSort.paSortCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_sort"))
    (hlet : ∀ i0, (ConLecheX86.F2.Prove.F1.PaLet.paLetCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_let"))
    (hproj : ∀ i0, (ConLecheX86.F2.Prove.F1.PaProj.paProjCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_proj"))
    (hnatval : ∀ i0 lr, (ConLecheX86.F2.Prove.F1.PaNatVal.paNatValCT VB[M, i0] lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_natval"))
    (hstrval : ∀ i0 lr, (ConLecheX86.F2.Prove.F1.PaStrVal.paStrValCT VB[M, i0] lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ i0 lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT VB[M, i0] lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_byteval")) :
    ∀ i0 (pre : Array ConLecheX86.Model.DeclH),
      (ConLecheX86.F2.Prove.F1.Rn.pgReadCT VB[M, i0] M.cStrbuf pre).Meets (dg + 32 + 80)
        (Kraken.Labels.label! "pg_line") ∧
      (ConLecheX86.F2.Prove.F1.Rn.pgApplyCT VB[M, i0] M.cStrbuf pre (fun _ _ => true)).Meets (dg + 32 + 16)
        (Kraken.Labels.label! "pg_apply") := by
  intro i0 pre
  have hd32 : dg + 32 < 2 ^ 64 := by omega
  have h16 : dg + 16 ≤ dg + 32 := by omega
  obtain ⟨_, hkap⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pg_apply
  obtain ⟨_, hv0⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_validate
  obtain ⟨_, hv1⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_unsafe
  obtain ⟨_, hv2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_flags
  obtain ⟨_, hv3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_nparams
  obtain ⟨_, hv4⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_alls
  obtain ⟨_, hv5⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_names_eq
  obtain ⟨_, hv6⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_flat
  obtain ⟨_, hv7⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_ctors
  obtain ⟨_, hv8⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_tele
  obtain ⟨_, hv9⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_recs
  have hval := ConLecheX86.F2.Prove.F1.PiValidate.pi_validate_meets hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Values.HpaApply.inf_pg_line_c16
  obtain ⟨_, hkws⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Leaf2_ps_skip_ws
  obtain ⟨_, hkpsn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Leaf2_ps_nat
  obtain ⟨_, hkpss⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3C16.inf3_ps_str
  obtain ⟨_, hkhex⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ps_hex
  obtain ⟨_, hkkey⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_key
  obtain ⟨_, hkbool⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_bool
  obtain ⟨_, hknl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_natlist
  obtain ⟨_, hkmeta⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Line1_pg_meta
  obtain ⟨_, hkgind⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pg_ind
  obtain ⟨_, hkobj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_obj
  obtain ⟨_, hkobjl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_objlist
  obtain ⟨_, hkdesc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_desc
  obtain ⟨_, hkdecl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_decl
  obtain ⟨_, hklps⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lps
  obtain ⟨_, hkpush⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_push
  obtain ⟨_, hkbuild⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind_build
  obtain ⟨_, hkires⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind_res
  obtain ⟨_, hkpind⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind
  have hws0 := ConLecheX86.F2.Compose.Values.f1_ps_skip_ws_of hkws
  have hpn0 := ConLecheX86.F2.Compose.Values.f1_ps_nat_of hkpsn
  have hps0 := ConLecheX86.F2.Prove.F1.PsStrC16.ps_str_meets hkpss
  have hhex16 := ConLecheX86.Hand.Prove.F1.PsHex.psHex_meets_code (ConLecheX86.F2.Compose.Values.HpaStrongB.ps_hex_code_eq_text ▸ hkhex) (by decide) hps0
  have hkey0 := ConLecheX86.F2.Compose.Values.f1_pi_key_of hkkey
  have hbool0 := ConLecheX86.F2.Compose.Values.f1_pi_bool_of hkbool
  have hnl32 := ConLecheX86.F2.Compose.Values.f1_pi_natlist_of hknl hws0 hpn0
  have hmeta48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pg_meta_of (code := ConLecheX86.Text.Version14.code)
    (ro := ConLecheX86.Text.Version14.rodata) hkmeta hws0
  have hind288 := ConLecheX86.F2.Compose.Values.f1_pg_ind_of hkgind hkobj hkobjl hkdesc hws0 hkey0 hpn0 hbool0 hnl32
  have hlps0 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_lps_of (code := ConLecheX86.Text.Version14.code)
    (ro := ConLecheX86.Text.Version14.rodata) hklps
  have hpush0 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_push_of (code := ConLecheX86.Text.Version14.code)
    (ro := ConLecheX86.Text.Version14.rodata) hkpush
  have hbuild48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_ind_build_of (code := ConLecheX86.Text.Version14.code)
    (ro := ConLecheX86.Text.Version14.rodata) hkbuild hlps0 hpush0
  have hdecl48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_decl_of (code := ConLecheX86.Text.Version14.code)
    (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lps
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_push hkdecl
  have hires32 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_ind_res_of (code := ConLecheX86.Text.Version14.code)
    (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_rlist hkires
  have hpind112 := ConLecheX86.F2.Prove.F1.PaInd.pa_ind_meets hkpind
    (ConLecheX86.F2.Prove.F1.PvUnsafe.pv_unsafe_meets hv1) (ConLecheX86.F2.Prove.F1.PvFlags.pv_flags_meets hv2)
    (ConLecheX86.F2.Prove.F1.PvNParams.pv_nparams_meets hv3) hires32 hval hbuild48
  have happ' := (happ i0).mono_room h16 hd32
  have hpi' := (hpi i0).mono_room h16 hd32
  have hlam' := (hlam i0).mono_room h16 hd32
  have hnstr' := (hnstr i0).mono_room h16 hd32
  have hnnum' := (hnnum i0).mono_room h16 hd32
  have hlsucc' := (hlsucc i0).mono_room h16 hd32
  have hlmax' := (hlmax i0).mono_room h16 hd32
  have hlimax' := (hlimax i0).mono_room h16 hd32
  have hlparam' := (hlparam i0).mono_room h16 hd32
  have hbvar' := (hbvar i0).mono_room h16 hd32
  have hsort' := (hsort i0).mono_room h16 hd32
  have hlet' := (hlet i0).mono_room h16 hd32
  have hproj' := (hproj i0).mono_room h16 hd32
  have hnatval' := fun lr => (hnatval i0 lr).mono_room h16 hd32
  have hstrval' := fun lr => (hstrval i0 lr).mono_room h16 hd32
  have hbyteval' := fun lr => (hbyteval i0 lr).mono_room h16 hd32
  have hdecl' := hdecl48.mono_room (d' := dg + 32) (by omega) hd32
  have hpind' := hpind112.mono_room (d' := dg + 32) (by show (112 : Nat) ≤ dg + 32; omega) hd32
  constructor
  · exact ConLecheX86.F2.Prove.F1.PgLineC16B.Twin.pg_line_reads hk (fun _ _ => true) (dc := dg + 32) (by omega)
      (hws0.mono_room (by omega) hd32) (hpn0.mono_room (by omega) hd32) (hps0.mono_room (by omega) hd32)
      (hhex16.mono_room (by omega) hd32) (hkey0.mono_room (by omega) hd32) (hbool0.mono_room (by omega) hd32)
      (hnl32.mono_room (by omega) hd32) (hmeta48.mono_room (by omega) hd32) (hind288.mono_room (by omega) hd32)
      happ' hpi' hlam' (hconst i0) hnstr' hnnum' hlsucc' hlmax' hlimax' hlparam' hbvar' hsort' hlet' hproj'
      hnatval' hstrval' hbyteval' hdecl' hpind' (fun _ _ => rfl)
  · exact ConLecheX86.F2.Prove.F1.Rn.PgApply.pg_apply_meets hkap (fun _ _ => true) (dc := dg + 32) (by omega)
      hnatval' happ' hpi' hlam' (hconst i0) hnstr' hnnum' hlsucc' hlmax' hlimax' hlparam' hbvar' hsort' hlet' hproj'
      hstrval' hbyteval' hdecl' hpind' (fun _ _ => rfl)

/-- **`pg_line`'s read and `pg_apply` in the text's host**, with no premise. -/
theorem calls_plugged [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (mp : ConLecheX86.F2.Compose.ValueM.MapAt) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img)
    (pre : Array ConLecheX86.Model.DeclH) :
    (ConLecheX86.F2.Prove.F1.Rn.pgReadCT VB[mp.M, i0] mp.M.cStrbuf pre).Meets 368 (Kraken.Labels.label! "pg_line") ∧
      (ConLecheX86.F2.Prove.F1.Rn.pgApplyCT VB[mp.M, i0] mp.M.cStrbuf pre (fun _ _ => true)).Meets 304
        (Kraken.Labels.label! "pg_apply") := by
  have hz : (0 : Nat) ≤ 256 := Nat.zero_le _
  have hb : (256 : Nat) < 2 ^ 64 := by decide
  have h16 : (256 : Nat) + 16 < 2 ^ 64 := by decide
  have h32 : (256 : Nat) + 32 < 2 ^ 64 := by decide
  have h48 : (48 : Nat) ≤ 256 := by decide
  obtain ⟨_, hkfix⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hkvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  obtain ⟨_, hkvarl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, hkis⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_intern_str
  obtain ⟨_, hknanon⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, hkmnstr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nstr
  obtain ⟨_, hklzero⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, hkmlsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, hkmlmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, hkmlparam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  obtain ⟨_, hkmllist⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, hkmsort⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, hkmconst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, hkmbvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkmfvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, hkmapp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkmlam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkmpi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkmlet⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkmproj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkmlimax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, hkmnnum⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nnum
  obtain ⟨_, hkmnatlit⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, hkmstrlit⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_strlit
  obtain ⟨_, hkmbytelit⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bytelit
  obtain ⟨_, hkmbignat⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bignat
  obtain ⟨_, hkfd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_from_dec
  obtain ⟨_, hkmul⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_mul1add
  obtain ⟨_, hkmake⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_make
  obtain ⟨_, hkapp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_app
  obtain ⟨_, hkpi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_pi
  obtain ⟨_, hklam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lam
  obtain ⟨_, hkconst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_const
  obtain ⟨_, hknstr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_nstr
  obtain ⟨_, hknnum⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_nnum
  obtain ⟨_, hklsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lsucc
  obtain ⟨_, hklmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lmax
  obtain ⟨_, hklimax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_limax
  obtain ⟨_, hklparam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lparam
  obtain ⟨_, hkbvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_bvar
  obtain ⟨_, hksort⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_sort
  obtain ⟨_, hklet⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_let
  obtain ⟨_, hkproj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_proj
  obtain ⟨_, hknatval⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_natval
  obtain ⟨_, hkstrval⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_strval
  obtain ⟨_, hkbyteval⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pa_byteval
  have hgf := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hkfix
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkfix
  have hgv := ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 hkvar
  have hstr := ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 hkis hkvar
  have hbytes := ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_bytes_meets_f2 hkis
    (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_room_f2 hkvar)
  have hnanon := ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 hknanon hkfix
  have hmnstr := ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets_full hkmnstr hkfix
  have hlzero := ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 hklzero hkfix
  have hmlsucc := ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full hkmlsucc hkfix
  have hmlmax := ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full hkmlmax hkfix
  have hmlparam := ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets_full hkmlparam hkfix
  have hmllist := ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 hkmllist hkvarl
  have hmsort := ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 hkmsort hkfix
  have hmconst := ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_d10 hkmconst hkfix
  have hmbvar := ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hkmbvar
  have hmfvar := ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 hkmfvar hkfix
  have hmapp := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkmapp
  have hmlam := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hkmlam
  have hmpi := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hkmpi
  have hmlet := ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hkmlet
  have hmproj := ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkmproj
  have hmlimax := ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets hkmlimax hgf0
  have hmnnum := ConLecheX86.F2.Prove.Store.MkNNum.st_mk_nnum_meets hkmnnum hgf
  have hmnatlit := ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_natlit_meets_f2 hkmnatlit hgf0
  have hmstrlit := ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_strlit_meets_f2 hkmstrlit hgf
  have hmbytelit := ConLecheX86.F2.Prove.Store.GenMkByteLit.byteLit_meets_code
    (ConLecheX86.F2.Compose.Values.HpaPluggedB.st_mk_bytelit_code_eq_text ▸ hkmbytelit) hgf
  have hfd := ConLecheX86.F2.Prove.Nat.Top.nat_from_dec_meets_all hkfd hkmul hkmake hkmnatlit hkfix hkmbignat hgv
  have hBM : ∀ i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img,
      ConLecheX86.F2.Prove.F10.BiInit.BiMakers0 TB[mp.M, i0] := fun i0 =>
    ConLecheX86.F2.Prove.F10.BiInit.Geo.biMakers_geo mp.M i0 hstr hnanon hmnstr hlzero hmlsucc hmlmax hmlparam
      hmllist hmsort hmconst hmbvar hmfvar hmapp hmlam hmpi hmproj
  have hTK := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Supply.TablesKeepGeo.tablesKeep_geo mp.M i0
  have hmis := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (x : String) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.internStrVC_geo mp.M i0 hstr 256 x
  have hmsl := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.mkStrLitVC_geo mp.M i0 hmstrlit 256 lr
  have hmib := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (b : ByteArray) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.internBytesVC_geo mp.M i0 hbytes 256 b
  have hmbl := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.mkByteLitVC_geo mp.M i0 hmbytelit 256 lr
  have hmnl := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.mkNatLitVC_geo mp.M i0 hmnatlit 256 lr
  have hmfd := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64)
      (ds : List UInt8) =>
    ConLecheX86.F2.Compose.Bridge.FromDecGeo.fromDecVC_geo mp.M mp.is i0 hfd h48 lr ds
  have hmnn := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkNNumVC_geo mp.M i0 hmnnum 256
  have hmli := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkLIMaxVC_geo mp.M i0 hmlimax 256
  have hmle := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkLetVC_geo mp.M i0 hmlet 256
  have hmpj := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkProjVC_geo mp.M i0 hmproj 256
  exact calls_strong (dg := 256) (by decide) (Nat.le_refl _) mp.M
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.app_fam (Tf := fun i0 => TB[mp.M, i0]) hTK hkapp h16
      (hmapp.mono_room hz hb))
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.pi_fam (Tf := fun i0 => TB[mp.M, i0]) hTK hkpi h16
      (hmpi.mono_room hz hb))
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.lam_fam (Tf := fun i0 => TB[mp.M, i0]) hTK hklam h16
      (hmlam.mono_room hz hb))
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.const_fam (Tf := fun i0 => TB[mp.M, i0]) hBM hkconst h32)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.nstr_fam (Tf := fun i0 => TB[mp.M, i0]) hBM hknstr h16 hmis)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.nnum_fam (Tf := fun i0 => TB[mp.M, i0]) hknnum h16 hmnn)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.lsucc_fam (Tf := fun i0 => TB[mp.M, i0]) hBM hklsucc h16)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.lmax_fam (Tf := fun i0 => TB[mp.M, i0]) hBM hklmax h16)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.limax_fam (Tf := fun i0 => TB[mp.M, i0]) hklimax h16 hmli)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.lparam_fam (Tf := fun i0 => TB[mp.M, i0]) hBM hklparam h16)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.bvar_fam (Tf := fun i0 => TB[mp.M, i0]) hBM hkbvar h16)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.sort_fam (Tf := fun i0 => TB[mp.M, i0]) hBM hksort h16)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.let_fam (Tf := fun i0 => TB[mp.M, i0]) hklet h16 hmle)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.proj_fam (Tf := fun i0 => TB[mp.M, i0]) hkproj h16 hmpj)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.natval_fam (Tf := fun i0 => TB[mp.M, i0]) hknatval h16 hmnl
      hmfd)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.strval_fam (Tf := fun i0 => TB[mp.M, i0]) hkstrval h16 hmis
      hmsl)
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.byteval_fam (Tf := fun i0 => TB[mp.M, i0])
      (ConLecheX86.F2.Compose.Values.HpaPluggedB.pa_byteval_code_eq_text ▸ hkbyteval) h16 hmib hmbl)
    i0 pre

end ConLecheX86.F2.Compose.Values.RnCalls
