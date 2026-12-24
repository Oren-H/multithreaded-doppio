import ConLecheX86.F2.Prove.F1.Gap.PsPickText
import ConLecheX86.F2.Prove.F1.Gap.PsPlainText
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Values.HpaApply
import ConLecheX86.F2.Compose.Supply.FrVRoom
import ConLecheX86.F2.Compose.Supply.FrVMakers
import ConLecheX86.F2.Compose.Supply.TablesKeepGeo
import ConLecheX86.F2.Compose.Bridge.MakersGeo
import ConLecheX86.F2.Prove.F1.RdLend
import ConLecheX86.F2.Prove.F1.Gap.FarMem
import ConLecheX86.F2.Prove.F1.Gap.FrParse
import ConLecheX86.F2.Prove.F1.Gap.PsMeets
import ConLecheX86.F2.Prove.F10.BiInit.HbiGeo
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.Store.AppRoomN
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.F1.Gap.PsMeetsText
import ConLecheX86.F2.Prove.F1.PsLines3MoreText
import ConLecheX86.F2.Prove.F1.Gap.FrParseText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.HpaLine

local notation "TB[" M ", " i0 "]" =>
  ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)

/-- **`pg_line`'s contract at the composition's views**, at every map a call is read at, every image `i0` of the front's tables and every prefix of records. -/
def HpgV : Prop :=
  ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (mp : ConLecheX86.F2.Compose.ValueM.MapAt) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) pre,
    (ConLecheX86.F2.Prove.F1.Gap.pgLineG (ConLecheX86.F2.Prove.F10.FrMainC16.frV TB[mp.M, i0])
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true)).Meets 424 (Kraken.Labels.label! "pg_line")

/-- **`fr_parse` in the text's host**, given `pg_line`. -/
theorem hpa_of_line (hpg : HpgV) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (mp : ConLecheX86.F2.Compose.ValueM.MapAt)
      (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) pre,
      (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Gap.frParseF
        (ConLecheX86.F2.Prove.F10.FrMainC16.frV
          (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M)
            (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP mp.M i0)))
        ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true))).Meets 552
        (Kraken.Labels.label! "fr_parse") := by
  intro _ _ mp i0 pre
  obtain ⟨_, hkfix⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hkvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  obtain ⟨_, hkis⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_intern_str
  obtain ⟨_, hknanon⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, hkmnstr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nstr
  obtain ⟨_, hklzero⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, hkmlsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, hkmlmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, hkmlparam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  obtain ⟨_, hkmllist⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, hkmsort⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, hkmconst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, hkmbvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkmfvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, hkmapp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkmlam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkmpi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkmproj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkmnnum⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nnum
  have hstr := ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 hkis hkvar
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
  have hmproj := ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkmproj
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
  have hd : (424 : Nat) < 2 ^ 64 := by decide
  have hz3 : (0 : Nat) ≤ 424 := Nat.zero_le _
  have hdw : (256 : Nat) ≤ 424 := by decide
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.HpaApply.inf_fr_parse_c16
  obtain ⟨_, hks⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.HpaApply.inf_ps_lines_c16
  obtain ⟨_, hkpl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ps_plain
  obtain ⟨_, hkpk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ps_pick
  obtain ⟨_, hkm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ps_lines_more
  haveI : ConLecheX86.F2.Prove.F1.PsLines2.LinesMore := ConLecheX86.F2.Prove.F1.PsLines2.linesMore_of hkm
  have hl := hpg mp i0 pre
  have hpl := ConLecheX86.F2.Prove.F1.Gap.ps_plain_meets (W := (ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) hkpl (fun _ _ => true) (dc := 424)
    (by decide) hl (hTK i0) ConLecheX86.F2.Compose.Supply.FrVMakers.declOK_frV
    (ConLecheX86.F2.Compose.Supply.FrVRoom.nameKeep_lineFcB mp.M.cStrbuf pre)
    (hmappR.mono_room hz3 hd) (hmlamR.mono_room hz3 hd) (hmpiR.mono_room hz3 hd)
    (fun y => (ConLecheX86.F2.Compose.Supply.FrVRoom.internStrVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.internStrVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hstrR y)).mono_room hdw hd)
    ((ConLecheX86.F2.Compose.Supply.FrVRoom.mkNStrVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkNStrVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmnstrR)).mono_room hdw hd)
    ((ConLecheX86.F2.Compose.Supply.FrVRoom.mkNNumVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkNNumVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmnnumR)).mono_room hdw hd)
    (fun hs => (ConLecheX86.F2.Compose.Supply.FrVMakers.mkLListVC_frV
      (ConLecheX86.Compose.Bridge.B11.meets_any ((hBM i0).llist hs) 256)).mono_room hdw hd)
    ((ConLecheX86.F2.Compose.Supply.FrVRoom.mkConstVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkConstVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmconstR)).mono_room hdw hd)
  have hps := ConLecheX86.F2.Prove.F1.Gap.ps_lines_meets (W := (ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) hks (fun _ _ => true) (dc := 424)
    (by decide) hl (hTK i0) ConLecheX86.F2.Compose.Supply.FrVMakers.declOK_frV
    (ConLecheX86.F2.Compose.Supply.FrVRoom.nameKeep_lineFcB mp.M.cStrbuf pre)
    (hmappR.mono_room hz3 hd) (hmlamR.mono_room hz3 hd) (hmpiR.mono_room hz3 hd)
    (fun y => (ConLecheX86.F2.Compose.Supply.FrVRoom.internStrVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.internStrVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hstrR y)).mono_room hdw hd)
    ((ConLecheX86.F2.Compose.Supply.FrVRoom.mkNStrVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkNStrVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmnstrR)).mono_room hdw hd)
    ((ConLecheX86.F2.Compose.Supply.FrVRoom.mkNNumVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkNNumVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmnnumR)).mono_room hdw hd)
    (fun hs => (ConLecheX86.F2.Compose.Supply.FrVMakers.mkLListVC_frV
      (ConLecheX86.Compose.Bridge.B11.meets_any ((hBM i0).llist hs) 256)).mono_room hdw hd)
    ((ConLecheX86.F2.Compose.Supply.FrVRoom.mkConstVRC_frV
      (ConLecheX86.F2.Compose.Bridge.B11.mkConstVRC_of_native (ConLecheX86.F2.Compose.Bridge.GeoLift.genPart_geo mp.M i0) hmconstR)).mono_room hdw hd) hpl
  have hpk := ConLecheX86.F2.Prove.F1.Gap.ps_pick_meets hkpk (fun _ _ => true) (dc := 504) (by decide) hps (ConLecheX86.F2.Prove.F1.Gap.atXl_none hpl)
  exact ConLecheX86.F2.Prove.F1.PsLines2.frParse_withRd (ConLecheX86.F2.Prove.F1.Gap.frParseF_of (ConLecheX86.F2.Prove.F1.Gap.fr_parse_meetsG hkf (fun _ _ => true) (dc := 504) (by decide)
    (ConLecheX86.F2.Prove.F10.FrMainC16.frV TB[mp.M, i0]).noro ((ConLecheX86.F2.Prove.F1.PsLines2.pgLineG_lend hl).mono_room (by decide) (by decide)) hpk))

end ConLecheX86.F2.Compose.Values.HpaLine
