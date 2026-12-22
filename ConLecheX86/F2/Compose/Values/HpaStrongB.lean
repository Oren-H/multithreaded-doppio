import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Prove.F1.PgLineText
import ConLecheX86.F2.Prove.F1.PaByteVal
import ConLecheX86.Hand.Prove.F1.PsHex
import ConLecheX86.F2.Prove.F1.ParseTwinC16
import ConLecheX86.F2.Prove.F1.PsLinesTwinTop
import ConLecheX86.F2.Prove.F10.FrMainKeepVW
import ConLecheX86.F2.Compose.Values.HpaApply
import ConLecheX86.F2.Compose.Values.PartF1
import ConLecheX86.F2.Compose.Values.StepF1
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3C16.Part4
import ConLecheX86.F2.Prove.F1.PsStrC16Text
import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F1.PaInd
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.TwinMakersB

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.F2.Compose.Values.HpaStrongB

/-- B's tables at the call's store image `i0`. -/
local notation "VB[" M ", " i0 "]" =>
  ConLecheX86.F2.Prove.F10.FrMainC16.frV
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0))

set_option maxRecDepth 8192 in
theorem ps_hex_code_eq_text : ConLecheX86.Text.Version9.fn.ps_hex = ConLecheX86.Hand.Prove.F1.PsHex.code := by rfl

theorem hpaB_of [XHost] {V : ConLecheX86.Prove.Store.Tables2} {cap : Nat} {room : Room} {kf ks k : Nat}
    (hkf : XInfixAt ConLecheX86.Text.F2.fn.fr_parse kf)
    (hks : XInfixAt ConLecheX86.Text.Version9.fn.ps_lines ks)
    (hk : XInfixAt ConLecheX86.Text.Version9.fn.pg_line k)
    {dc : Nat} (hdc : dc + 80 + 136 < 2 ^ 64)
    (hws : ConLecheX86.Prove.F1.SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : ConLecheX86.Prove.F1.PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : ConLecheX86.Prove.F1.PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hhex : ConLecheX86.Hand.Prove.F1.PsHex.psHexC.Meets dc (Kraken.Labels.label! "ps_hex"))
    (hkey : ConLecheX86.Prove.F1.Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (hlist : ConLecheX86.Prove.F1.NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (hmeta : ConLecheX86.Prove.F1.PgMeta.metaC.Meets dc (Kraken.Labels.label! "pg_meta"))
    (hind : ConLecheX86.Prove.F1.PgInd.pgIndC.Meets dc (Kraken.Labels.label! "pg_ind"))
    (hdecl : ConLecheX86.Prove.F1.PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hpind : ConLecheX86.F2.Prove.F1.PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hpf : ConLecheX86.Prove.F1.PfNat.pfNatC.Meets (dc + 80) (Kraken.Labels.label! "pf_nat"))
    (hroom : ∀ ds dh, room ds dh = true)
    (happ : (ConLecheX86.F2.Prove.F1.PaApp.paAppCT V).Meets dc (Kraken.Labels.label! "pa_app"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 V)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (hpi : (ConLecheX86.F2.Prove.F1.PaPi.paPiCT V).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (ConLecheX86.F2.Prove.F1.PaLam.paLamCT V).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (ConLecheX86.F2.Prove.F1.PaConst.paConstCT V).Meets dc (Kraken.Labels.label! "pa_const"))
    (hnstr : (ConLecheX86.F2.Prove.F1.PaNStr.paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (ConLecheX86.F2.Prove.F1.PaNNum.paNNumCT V).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (ConLecheX86.F2.Prove.F1.PaLSucc.paLSuccCT V).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (ConLecheX86.F2.Prove.F1.PaLMax.paLMaxCT V).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (ConLecheX86.F2.Prove.F1.PaLIMax.paLIMaxCT V).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (ConLecheX86.F2.Prove.F1.PaLParam.paLParamCT V).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (ConLecheX86.F2.Prove.F1.PaBVar.paBVarCT V).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (ConLecheX86.F2.Prove.F1.PaSort.paSortCT V).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (ConLecheX86.F2.Prove.F1.PaLet.paLetCT V).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (ConLecheX86.F2.Prove.F1.PaProj.paProjCT V).Meets dc (Kraken.Labels.label! "pa_proj"))
    (hnatval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaNatVal.paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (hstrval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaStrVal.paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT V lr).Meets dc
      (Kraken.Labels.label! "pa_byteval")) :
    ∀ pre, (ConLecheX86.F2.Prove.Twin.frParseCT V
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB cap).view pre) room).Meets (dc + 80 + 64 + 48)
      (Kraken.Labels.label! "fr_parse") := fun pre =>
  have hle : dc ≤ dc + 80 := Nat.le_add_right _ _
  have h80 : dc + 80 < 2 ^ 64 := by omega
  have h144 : dc + 80 + 64 < 2 ^ 64 := by omega
  have hpg := ConLecheX86.F2.Prove.F1.PgLineC16B.Twin.pg_line_meets' (V := V) (cap := cap) (pre := pre) hk room
    (by omega) hws hnat hstr hhex hkey hbool hlist hmeta hind happ hpi hlam hconst hnstr hnnum hlsucc hlmax hlimax
    hlparam hbvar hsort hlet hproj hnatval hstrval hbyteval hdecl hpind hroom
  ConLecheX86.F2.Prove.F1.FrParseTwinC16.fr_parse_meetsT hkf room (by omega) V.noro
    (hpg.mono_room (by omega) h144)
    (ConLecheX86.F2.Prove.F1.PsLinesC16.ps_lines_meetsT hks room (by omega) hpf hpg
      hV (hmk.mono_room hle h80) (hmkl.mono_room hle h80) (hmkp.mono_room hle h80))

theorem hpa_strong_c16 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    {dg : Nat} (hdf : dg + 32 + 80 + 136 < 2 ^ 64) (hlow : 256 ≤ dg)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (happ : ∀ i0, (ConLecheX86.F2.Prove.F1.PaApp.paAppCT VB[M, i0]).Meets (dg + 16)
      (Kraken.Labels.label! "pa_app"))
    (hV : ∀ i0, ConLecheX86.Prove.Store.TablesKeep2 VB[M, i0])
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiC.Meets dg (Kraken.Labels.label! "st_mk_pi"))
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
    ∀ i0 pre,
      (ConLecheX86.F2.Prove.Twin.frParseCT VB[M, i0]
        ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB M.cStrbuf).view pre)
        (fun _ _ => true)).Meets (dg + 32 + 80 + 64 + 48)
        (Kraken.Labels.label! "fr_parse") := by
  intro i0 pre
  have hd32 : dg + 32 < 2 ^ 64 := by omega
  have hd80 : dg + 32 + 80 < 2 ^ 64 := by omega
  have h16 : dg + 16 ≤ dg + 32 := by omega
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Values.HpaApply.inf_fr_parse_c16
  obtain ⟨_, hks⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Values.HpaApply.inf_ps_lines_c16
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Values.HpaApply.inf_pg_line_c16
  obtain ⟨_, hv0⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_validate
  obtain ⟨_, hv1⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_unsafe
  obtain ⟨_, hv2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_flags
  obtain ⟨_, hv3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_nparams
  obtain ⟨_, hv4⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_alls
  obtain ⟨_, hv5⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_names_eq
  obtain ⟨_, hv6⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_flat
  obtain ⟨_, hv7⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_ctors
  obtain ⟨_, hv8⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_tele
  obtain ⟨_, hv9⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_recs
  have hval := ConLecheX86.F2.Prove.F1.PiValidate.pi_validate_meets hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  obtain ⟨_, hkws⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Leaf2_ps_skip_ws
  obtain ⟨_, hkpsn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Leaf2_ps_nat
  obtain ⟨_, hkpss⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3C16.inf3_ps_str
  obtain ⟨_, hkhex⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ps_hex
  obtain ⟨_, hkkey⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_key
  obtain ⟨_, hkbool⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_bool
  obtain ⟨_, hknl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_natlist
  obtain ⟨_, hkmeta⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Line1_pg_meta
  obtain ⟨_, hkgind⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pg_ind
  obtain ⟨_, hkobj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_obj
  obtain ⟨_, hkobjl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_objlist
  obtain ⟨_, hkdesc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_desc
  obtain ⟨_, hkdecl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_decl
  obtain ⟨_, hklps⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lps
  obtain ⟨_, hkpush⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_push
  obtain ⟨_, hkbuild⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind_build
  obtain ⟨_, hkires⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind_res
  obtain ⟨_, hkpind⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind
  obtain ⟨_, hkpf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Leaf2_pf_nat
  have hws0 := ConLecheX86.F2.Compose.Values.f1_ps_skip_ws_of hkws
  have hpn0 := ConLecheX86.F2.Compose.Values.f1_ps_nat_of hkpsn
  have hps0 := ConLecheX86.F2.Prove.F1.PsStrC16.ps_str_meets hkpss
  have hhex16 := ConLecheX86.Hand.Prove.F1.PsHex.psHex_meets_code (ps_hex_code_eq_text ▸ hkhex) (by decide) hps0
  have hkey0 := ConLecheX86.F2.Compose.Values.f1_pi_key_of hkkey
  have hbool0 := ConLecheX86.F2.Compose.Values.f1_pi_bool_of hkbool
  have hnl32 := ConLecheX86.F2.Compose.Values.f1_pi_natlist_of hknl hws0 hpn0
  have hmeta48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pg_meta_of (code := ConLecheX86.Text.Version9.code)
    (ro := ConLecheX86.Text.Version9.rodata) hkmeta hws0
  have hind288 := ConLecheX86.F2.Compose.Values.f1_pg_ind_of hkgind hkobj hkobjl hkdesc hws0 hkey0 hpn0 hbool0 hnl32
  have hlps0 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_lps_of (code := ConLecheX86.Text.Version9.code)
    (ro := ConLecheX86.Text.Version9.rodata) hklps
  have hpush0 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_push_of (code := ConLecheX86.Text.Version9.code)
    (ro := ConLecheX86.Text.Version9.rodata) hkpush
  have hbuild48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_ind_build_of (code := ConLecheX86.Text.Version9.code)
    (ro := ConLecheX86.Text.Version9.rodata) hkbuild hlps0 hpush0
  have hdecl48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_decl_of (code := ConLecheX86.Text.Version9.code)
    (ro := ConLecheX86.Text.Version9.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lps
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_push hkdecl
  have hires32 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_ind_res_of (code := ConLecheX86.Text.Version9.code)
    (ro := ConLecheX86.Text.Version9.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_rlist hkires
  have hpind112 := ConLecheX86.F2.Prove.F1.PaInd.pa_ind_meets hkpind
    (ConLecheX86.F2.Prove.F1.PvUnsafe.pv_unsafe_meets hv1) (ConLecheX86.F2.Prove.F1.PvFlags.pv_flags_meets hv2)
    (ConLecheX86.F2.Prove.F1.PvNParams.pv_nparams_meets hv3) hires32 hval hbuild48
  have hpf0 := ConLecheX86.F2.Compose.Values.f1_pf_nat_of hkpf
  exact hpaB_of (V := VB[M, i0]) (cap := M.cStrbuf) hkf hks hk (dc := dg + 32) hdf
    (hws0.mono_room (by omega) hd32)
    (hpn0.mono_room (by omega) hd32)
    (hps0.mono_room (by omega) hd32)
    (hhex16.mono_room (by omega) hd32)
    (hkey0.mono_room (by omega) hd32)
    (hbool0.mono_room (by omega) hd32)
    (hnl32.mono_room (by omega) hd32)
    (hmeta48.mono_room (by omega) hd32)
    (hind288.mono_room (by omega) hd32)
    (hdecl48.mono_room (by omega) hd32)
    (hpind112.mono_room (by show (112 : Nat) ≤ dg + 32; omega) hd32)
    (hpf0.mono_room (by omega) hd80)
    (fun _ _ => rfl)
    ((happ i0).mono_room h16 hd32) (hV i0) (hmk.mono_room (by omega) hd32)
    (hmkl.mono_room (by omega) hd32) (hmkp.mono_room (by omega) hd32)
    ((hpi i0).mono_room h16 hd32) ((hlam i0).mono_room h16 hd32)
    (hconst i0)
    ((hnstr i0).mono_room h16 hd32) ((hnnum i0).mono_room h16 hd32)
    ((hlsucc i0).mono_room h16 hd32) ((hlmax i0).mono_room h16 hd32) ((hlimax i0).mono_room h16 hd32)
    ((hlparam i0).mono_room h16 hd32) ((hbvar i0).mono_room h16 hd32) ((hsort i0).mono_room h16 hd32)
    ((hlet i0).mono_room h16 hd32) ((hproj i0).mono_room h16 hd32)
    (fun lr => (hnatval i0 lr).mono_room h16 hd32) (fun lr => (hstrval i0 lr).mono_room h16 hd32)
    (fun lr => (hbyteval i0 lr).mono_room h16 hd32) pre

end ConLecheX86.F2.Compose.Values.HpaStrongB
