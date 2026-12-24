import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3C16.Part4
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Values.HpaApply
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Compose.Values.PartF1
import ConLecheX86.F2.Compose.Values.StepF1
import ConLecheX86.F2.Compose.Supply.PartAppliersFrV
import ConLecheX86.F2.Compose.Supply.TablesKeepGeo
import ConLecheX86.F2.Compose.Bridge.MakersGeo
import ConLecheX86.F2.Compose.Bridge.FromDecGeo
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgLineG
import ConLecheX86.F2.Prove.F1.PaInd
import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F1.PsStrC16Text
import ConLecheX86.Hand.Prove.F1.PsHex
import ConLecheX86.F2.Prove.F10.BiInit.LiftGeoLit
import ConLecheX86.F2.Prove.F10.BiInit.HbiGeo
import ConLecheX86.F2.Prove.Nat.NatTop
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenMkByteLit2
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F1.PaIndText
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgLineGText
import ConLecheX86.F2.Prove.F1.Gap.MskOffText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.F1.PiValidateText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.HpgPlugged

local notation "TB[" M ", " i0 "]" =>
  ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)

set_option maxRecDepth 8192 in
theorem st_mk_bytelit_code_eq_text :
    ConLecheX86.Text.Version26.fn.st_mk_bytelit = ConLecheX86.F2.Prove.Store.GenMkByteLit.code := by rfl

set_option maxRecDepth 8192 in
theorem ps_hex_code_eq_text : ConLecheX86.Text.Version26.fn.ps_hex = ConLecheX86.Hand.Prove.F1.PsHex.code := by rfl

open ConLecheX86.F2.Compose.Supply.AppliersFrV in
/-- **`pg_line` in the text's host.** -/
theorem hpg_plugged :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (mp : ConLecheX86.F2.Compose.ValueM.MapAt) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) pre,
      (ConLecheX86.F2.Prove.F1.Gap.pgLineG (ConLecheX86.F2.Prove.F10.FrMainC16.frV TB[mp.M, i0])
        ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true)).Meets 424 (Kraken.Labels.label! "pg_line") := by
  intro _ _ mp i0 pre
  have hz : (0 : Nat) ≤ 240 := Nat.zero_le _
  have hb : (240 : Nat) < 2 ^ 64 := by decide
  have h16 : (240 : Nat) + 16 < 2 ^ 64 := by decide
  have h32 : (240 : Nat) + 32 < 2 ^ 64 := by decide
  have h48' : (240 : Nat) + 48 < 2 ^ 64 := by decide
  have h48 : (48 : Nat) ≤ 240 := by decide
  have hd : (344 : Nat) < 2 ^ 64 := by decide
  have l16 : (240 : Nat) + 16 ≤ 344 := by decide
  have l32 : (240 : Nat) + 32 ≤ 344 := by decide
  obtain ⟨_, hkfix⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hkvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  obtain ⟨_, hkis⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_intern_str
  obtain ⟨_, hknanon⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, hkmnstr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nstr
  obtain ⟨_, hklzero⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, hkmlsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, hkmlmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, hkmlparam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  obtain ⟨_, hkmllist⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, hkmsort⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, hkmconst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, hkmbvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkmfvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, hkmapp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkmlam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkmpi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkmlet⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkmproj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkmlimax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, hkmnnum⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nnum
  obtain ⟨_, hkmnatlit⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, hkmstrlit⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_strlit
  obtain ⟨_, hkmbytelit⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bytelit
  obtain ⟨_, hkmbignat⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bignat
  obtain ⟨_, hkfd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_from_dec
  obtain ⟨_, hkmul⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_mul1add
  obtain ⟨_, hkmake⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_make
  obtain ⟨_, hkapp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_app
  obtain ⟨_, hkpi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_pi
  obtain ⟨_, hklam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lam
  obtain ⟨_, hkconst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_const
  obtain ⟨_, hknstr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_nstr
  obtain ⟨_, hknnum⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_nnum
  obtain ⟨_, hklsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lsucc
  obtain ⟨_, hklmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lmax
  obtain ⟨_, hklimax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_limax
  obtain ⟨_, hklparam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lparam
  obtain ⟨_, hkbvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_bvar
  obtain ⟨_, hksort⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_sort
  obtain ⟨_, hklet⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_let
  obtain ⟨_, hkproj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_proj
  obtain ⟨_, hknatval⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_natval
  obtain ⟨_, hkstrval⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_strval
  obtain ⟨_, hkbyteval⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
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
  have hmllist := ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 hkmllist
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
    (st_mk_bytelit_code_eq_text ▸ hkmbytelit) hgf
  have hfd := ConLecheX86.F2.Prove.Nat.Top.nat_from_dec_meets_all hkfd hkmul hkmake hkmnatlit hkfix hkmbignat hgv
  have hBM : ∀ i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img,
      ConLecheX86.F2.Prove.F10.BiInit.BiMakers0 TB[mp.M, i0] := fun i0 =>
    ConLecheX86.F2.Prove.F10.BiInit.Geo.biMakers_geo mp.M i0 hstr hnanon hmnstr hlzero hmlsucc hmlmax hmlparam
      hmllist hmsort hmconst hmbvar hmfvar hmapp hmlam hmpi hmproj
  have hTK := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Supply.TablesKeepGeo.tablesKeep_geo mp.M i0
  have hmis := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (x : String) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.internStrVC_geo mp.M i0 hstr 240 x
  have hmsl := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.mkStrLitVC_geo mp.M i0 hmstrlit 240 lr
  have hmib := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (b : ByteArray) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.internBytesVC_geo mp.M i0 hbytes 240 b
  have hmbl := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.mkByteLitVC_geo mp.M i0 hmbytelit 240 lr
  have hmnl := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64) =>
    ConLecheX86.F2.Prove.F10.BiInit.GeoLit.mkNatLitVC_geo mp.M i0 hmnatlit 240 lr
  have hmfd := fun (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) (lr : BitVec 64)
      (ds : List UInt8) =>
    ConLecheX86.F2.Compose.Bridge.FromDecGeo.fromDecVC_geo mp.M mp.is i0 hfd h48 lr ds
  have hmnn := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkNNumVC_geo mp.M i0 hmnnum 240
  have hmli := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkLIMaxVC_geo mp.M i0 hmlimax 240
  have hmle := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkLetVC_geo mp.M i0 hmlet 240
  have hmpj := fun i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img =>
    ConLecheX86.F2.Compose.Bridge.GeoLift.mkProjVC_geo mp.M i0 hmproj 240
  obtain ⟨_, hv0⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_validate
  obtain ⟨_, hv1⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_unsafe
  obtain ⟨_, hv2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_flags
  obtain ⟨_, hv3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_nparams
  obtain ⟨_, hv4⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_alls
  obtain ⟨_, hv5⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_names_eq
  obtain ⟨_, hv6⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_flat
  obtain ⟨_, hv7⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_ctors
  obtain ⟨_, hv8⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_tele
  obtain ⟨_, hv9⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pv_recs
  have hval := ConLecheX86.F2.Prove.F1.PiValidate.pi_validate_meets hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  obtain ⟨_, hkws⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Leaf2_ps_skip_ws
  obtain ⟨_, hkpsn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Leaf2_ps_nat
  obtain ⟨_, hkid⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ps_id
  obtain ⟨_, hkpss⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3C16.inf3_ps_str
  obtain ⟨_, hkhex⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ps_hex
  obtain ⟨_, hkkey⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_key
  obtain ⟨_, hkbool⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_bool
  obtain ⟨_, hknl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_natlist
  obtain ⟨_, hkmeta⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Line1_pg_meta
  obtain ⟨_, hkgind⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pg_ind
  obtain ⟨_, hkobj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_obj
  obtain ⟨_, hkobjl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_objlist
  obtain ⟨_, hkdesc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Ind_pi_desc
  obtain ⟨_, hkdecl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_decl
  obtain ⟨_, hklps⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lps
  obtain ⟨_, hkpush⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_push
  obtain ⟨_, hkbuild⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind_build
  obtain ⟨_, hkires⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind_res
  obtain ⟨_, hkpind⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_ind
  have hws0 := ConLecheX86.F2.Compose.Values.f1_ps_skip_ws_of hkws
  have hpn0 := ConLecheX86.F2.Compose.Values.f1_ps_nat_of hkpsn
  have hps0 := ConLecheX86.F2.Prove.F1.PsStrC16.ps_str_meets hkpss
  have hhex16 := ConLecheX86.Hand.Prove.F1.PsHex.psHex_meets_code (ps_hex_code_eq_text ▸ hkhex) (by decide) hps0
  have hkey0 := ConLecheX86.F2.Compose.Values.f1_pi_key_of hkkey
  have hbool0 := ConLecheX86.F2.Compose.Values.f1_pi_bool_of hkbool
  have hoff32 := ConLecheX86.F2.Prove.F1.Gap.msk_off_meets (ro := ConLecheX86.Text.Version26.rodata)
  have hid80 := ConLecheX86.F2.Compose.Values.f1_ps_id_of hkid hoff32
  have hid40 := ConLecheX86.F2.Compose.Values.f1_ps_id_opr_of hkid hoff32
  have hnl88 := ConLecheX86.F2.Compose.Values.f1_pi_natlist_of hknl hws0 hid40
  have hmeta48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pg_meta_of (code := ConLecheX86.Text.Version26.code)
    (ro := ConLecheX86.Text.Version26.rodata) hkmeta hws0
  have hind344 := ConLecheX86.F2.Compose.Values.f1_pg_ind_of hkgind hkobj hkobjl hknl hkdesc hws0 hkey0 hid40 hpn0 hbool0
  have hlps0 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_lps_of (code := ConLecheX86.Text.Version26.code)
    (ro := ConLecheX86.Text.Version26.rodata) hklps
  have hpush0 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_push_of (code := ConLecheX86.Text.Version26.code)
    (ro := ConLecheX86.Text.Version26.rodata) hkpush
  have hbuild48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_ind_build_of (code := ConLecheX86.Text.Version26.code)
    (ro := ConLecheX86.Text.Version26.rodata) hkbuild hlps0 hpush0
  have hdecl48 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_decl_of (code := ConLecheX86.Text.Version26.code)
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_lps
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_push hkdecl
  have hires32 := ConLecheX86.F2.Compose.Values.StepF1.f1_pa_ind_res_of (code := ConLecheX86.Text.Version26.code)
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_pa_rlist hkires
  have hpind112 := ConLecheX86.F2.Prove.F1.PaInd.pa_ind_meets hkpind
    (ConLecheX86.F2.Prove.F1.PvUnsafe.pv_unsafe_meets hv1) (ConLecheX86.F2.Prove.F1.PvFlags.pv_flags_meets hv2)
    (ConLecheX86.F2.Prove.F1.PvNParams.pv_nparams_meets hv3) hires32 hval hbuild48
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Values.HpaApply.inf_pg_line_c16
  obtain ⟨_, hkgap⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pa_gap
  have hgap := gap_meets_text hkgap
  have hTKi := hTK i0
  have hBMi := hBM i0
  have a_app := app_frV (T := TB[mp.M, i0]) (dg := 240) hTKi (hmapp.mono_room hz hb) hkapp h16 hgap
  have a_pi := pi_frV (T := TB[mp.M, i0]) (dg := 240) hTKi (hmpi.mono_room hz hb) hkpi h16 hgap
  have a_lam := lam_frV (T := TB[mp.M, i0]) (dg := 240) hTKi (hmlam.mono_room hz hb) hklam h16 hgap
  have a_const := const_frV (T := TB[mp.M, i0]) (dg := 240) hBMi hkconst h48' hgap
  have a_nstr := nstr_frV (T := TB[mp.M, i0]) (dg := 240) hBMi (hmis i0) hknstr h32 hgap
  have a_nnum := nnum_frV (T := TB[mp.M, i0]) (dg := 240) (hmnn i0) hknnum h16 hgap
  have a_lsucc := lsucc_frV (T := TB[mp.M, i0]) (dg := 240) hBMi hklsucc h16 hgap
  have a_lmax := lmax_frV (T := TB[mp.M, i0]) (dg := 240) hBMi hklmax h16 hgap
  have a_limax := limax_frV (T := TB[mp.M, i0]) (dg := 240) (hmli i0) hklimax h16 hgap
  have a_lparam := lparam_frV (T := TB[mp.M, i0]) (dg := 240) hBMi hklparam h16 hgap
  have a_bvar := bvar_frV (T := TB[mp.M, i0]) (dg := 240) hBMi hkbvar h16 hgap
  have a_sort := sort_frV (T := TB[mp.M, i0]) (dg := 240) hBMi hksort h16 hgap
  have a_let := let_frV (T := TB[mp.M, i0]) (dg := 240) (hmle i0) hklet h16 hgap
  have a_proj := proj_frV (T := TB[mp.M, i0]) (dg := 240) (hmpj i0) hkproj h16 hgap
  have a_natval := natval_frV (T := TB[mp.M, i0]) (dg := 240) (hmnl i0) (hmfd i0) hknatval h16 hgap
  have a_strval := strval_frV (T := TB[mp.M, i0]) (dg := 240) (hmis i0) (hmsl i0) hkstrval h16 hgap
  have a_byteval := byteval_frV (T := TB[mp.M, i0]) (dg := 240) (hmib i0) (hmbl i0) hkbyteval h16 hgap
  exact ConLecheX86.F2.Prove.F1.Gap.PgL.pg_line_meetsG (V := ConLecheX86.F2.Prove.F10.FrMainC16.frV TB[mp.M, i0]) (cap := mp.M.cStrbuf) (pre := pre) hk (fun _ _ => true) (dc := 344)
    (by decide)
    (hws0.mono_room (by decide) hd)
    (hpn0.mono_room (by decide) hd)
    (hps0.mono_room (by decide) hd)
    (hhex16.mono_room (by decide) hd)
    (hkey0.mono_room (by decide) hd)
    (hbool0.mono_room (by decide) hd)
    (hid80.mono_room (by omega) hd)
    (hnl88.mono_room (by decide) hd)
    (hmeta48.mono_room (by decide) hd)
    hind344
    (a_app.mono_room l16 hd)
    (a_pi.mono_room l16 hd)
    (a_lam.mono_room l16 hd)
    (a_const.mono_room (by decide) hd)
    (a_nstr.mono_room l32 hd)
    (a_nnum.mono_room l16 hd)
    (a_lsucc.mono_room l16 hd)
    (a_lmax.mono_room l16 hd)
    (a_limax.mono_room l16 hd)
    (a_lparam.mono_room l16 hd)
    (a_bvar.mono_room l16 hd)
    (a_sort.mono_room l16 hd)
    (a_let.mono_room l16 hd)
    (a_proj.mono_room l16 hd)
    (fun lr => (a_natval lr).mono_room l16 hd)
    (fun lr => (a_strval lr).mono_room l16 hd)
    (fun lr => (a_byteval lr).mono_room l16 hd)
    (hdecl48.mono_room (by decide) hd)
    (hpind112.mono_room (by show (112 : Nat) ≤ 344; decide) hd)
    (fun _ _ => rfl)

end ConLecheX86.F2.Compose.Values.HpgPlugged
