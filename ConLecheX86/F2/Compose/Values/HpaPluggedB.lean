import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Values.HpaStrongB
import ConLecheX86.F2.Compose.Supply.PartAppliersFrV
import ConLecheX86.F2.Compose.Supply.FrVRoom
import ConLecheX86.F2.Prove.Store.AppRoomN
import ConLecheX86.F2.Compose.Supply.TablesKeepGeo
import ConLecheX86.F2.Compose.Bridge.MakersGeo
import ConLecheX86.F2.Compose.Bridge.FromDecGeo
import ConLecheX86.F2.Prove.F10.BiInit.LiftGeoLit
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.F2.Prove.F10.BiInit.HbiGeo
import ConLecheX86.F2.Prove.Nat.NatTop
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

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.HpaPluggedB

local notation "TB[" M ", " i0 "]" =>
  ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)

set_option maxRecDepth 8192 in
theorem pa_byteval_code_eq_text :
    ConLecheX86.Text.Version14.fn.pa_byteval = ConLecheX86.F2.Prove.F1.PaByteVal.code := by rfl

set_option maxRecDepth 8192 in
theorem st_mk_bytelit_code_eq_text :
    ConLecheX86.Text.Version14.fn.st_mk_bytelit = ConLecheX86.F2.Prove.Store.GenMkByteLit.code := by rfl

theorem hpa_plugged :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (mp : ConLecheX86.F2.Compose.ValueM.MapAt)
      (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) pre,
      (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.Twin.frParseCT
        (ConLecheX86.F2.Prove.F10.FrMainC16.frV
          (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M)
            (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP mp.M i0)))
        ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true))).Meets 496
        (Kraken.Labels.label! "fr_parse") := by
  intro _ _ mp i0 pre
  have hz : (0 : Nat) ≤ 256 := Nat.zero_le _
  have hb : (256 : Nat) < 2 ^ 64 := by decide
  have h16 : (256 : Nat) + 16 < 2 ^ 64 := by decide
  have h32 : (256 : Nat) + 32 < 2 ^ 64 := by decide
  have hdf : (256 : Nat) + 32 + 80 + 152 < 2 ^ 64 := by decide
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
    (st_mk_bytelit_code_eq_text ▸ hkmbytelit) hgf
  have hfd := ConLecheX86.F2.Prove.Nat.Top.nat_from_dec_meets_all hkfd hkmul hkmake hkmnatlit hkfix hkmbignat hgv
  have hmappR := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_room hkmapp
  have hmlamR := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets_room hkmlam
  have hmpiR := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets_room hkmpi
  have hstrR := ConLecheX86.F2.Prove.Store.st_intern_str_room hkis hkvar
  have hmnstrR := ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_room hkmnstr hkfix
  have hmnnumR := ConLecheX86.F2.Prove.Store.MkNNum.st_mk_nnum_room hkmnnum hkfix
  have hmconstR := ConLecheX86.F2.Prove.Store.st_mk_const_room hkmconst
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
  exact ConLecheX86.F2.Compose.Values.HpaStrongB.hpa_strong_c16 (dg := 256) hdf (Nat.le_refl _) mp.M
    (ConLecheX86.F2.Compose.Supply.AppliersFrV.app_fam (Tf := fun i0 => TB[mp.M, i0]) hTK hkapp h16
      (hmapp.mono_room hz hb))
    hTK (hmappR.mono_room hz hb) (hmlamR.mono_room hz hb) (hmpiR.mono_room hz hb)
    (fun i0 y => ConLecheX86.F2.Compose.Supply.FrVRoom.internStrVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.internStrVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hstrR y))
    (fun i0 => ConLecheX86.F2.Compose.Supply.FrVRoom.mkNStrVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkNStrVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmnstrR))
    (fun i0 => ConLecheX86.F2.Compose.Supply.FrVRoom.mkNNumVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkNNumVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmnnumR))
    (fun i0 hs => ConLecheX86.F2.Compose.Supply.FrVMakers.mkLListVC_frV
      (ConLecheX86.Compose.Bridge.B11.meets_any ((hBM i0).llist hs) 256))
    (fun i0 => ConLecheX86.F2.Compose.Supply.FrVRoom.mkConstVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkConstVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmconstR))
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
      (pa_byteval_code_eq_text ▸ hkbyteval) h16 hmib hmbl)
    i0 pre

end ConLecheX86.F2.Compose.Values.HpaPluggedB
