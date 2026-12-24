import ConLecheX86.F2.FlushCone.Cap16.MakersDwlC16
import ConLecheX86.F2.Prove.F1.ReaderTexts
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Compose.Placed3C16.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Store.GenVarProof2Text
import ConLecheX86.F2.Prove.Store.GenChunkMkStr2Text
import ConLecheX86.F2.Prove.Store.GenChunkMk2Text
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkNNum2Text
import ConLecheX86.F2.Prove.Store.MkNStr2Text
import ConLecheX86.F2.Prove.Store.MkLParam2Text
import ConLecheX86.F2.Prove.Store.MkLIMax2Text
import ConLecheX86.F2.Prove.Store.MkLMax2Text
import ConLecheX86.F2.Prove.Store.MkLSucc2Text
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Store.GenMkLit2Text
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.Cap16 (Makers)
open ConLecheX86.F2.Prove.Cap16.Part119 (PV)

namespace ConLecheX86.F2.Prove.Cap16.Makers54C16

variable [XHost]

theorem makers_dwl_f2 {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro] (LF : Lifts)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (hll : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (his : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str")) :
    Makers PV := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_gen_fix
  have hgf := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 h_gf
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf
  obtain ⟨_, h_nanon⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_nanon
  obtain ⟨_, h_lzero⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_lzero
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_pi
  obtain ⟨_, h_bvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_bvar
  obtain ⟨_, h_fvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_fvar
  obtain ⟨_, h_sort⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_sort
  obtain ⟨_, h_const⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_const
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_let
  obtain ⟨_, h_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_proj
  obtain ⟨_, h_natlit⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_natlit
  obtain ⟨_, h_strlit⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_strlit
  obtain ⟨_, h_bytelit⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bytelit
  obtain ⟨_, h_lsucc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_lsucc
  obtain ⟨_, h_lmax⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_lmax
  obtain ⟨_, h_limax⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_limax
  obtain ⟨_, h_lparam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_lparam
  obtain ⟨_, h_nstr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_nstr
  obtain ⟨_, h_nnum⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_nnum
  obtain ⟨_, h_bignat⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_bignat
  exact {
    nanon := LF.nanon (ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets h_nanon hgf)
    lzero := LF.lzero (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets h_lzero hgf0)
    app := LF.app (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app)
    lam := LF.lam (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h_lam)
    pi := LF.pi (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi)
    bvar := LF.bvar (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h_bvar)
    fvar := LF.fvar (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 h_fvar hgf0)
    sort := LF.sort (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 h_sort hgf0)
    const := LF.const (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 h_const hgf0)
    letE := LF.letE (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h_let)
    proj := LF.proj (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h_proj)
    natLit := LF.natLit (ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_natlit_meets_f2 h_natlit hgf0)
    strLit := LF.strLit (ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_strlit_meets_f2 h_strlit hgf)
    byteLit := LF.byteLit (ConLecheX86.F2.Prove.F1.ReaderTexts.st_mk_bytelit_meets h_bytelit hgf)
    lsucc := LF.lsucc (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets h_lsucc hgf0)
    lmax := LF.lmax (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets h_lmax hgf0)
    limax := LF.limax (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets h_limax hgf0)
    lparam := LF.lparam (ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets h_lparam hgf)
    nstr := LF.nstr (ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets h_nstr hgf0)
    nnum := LF.nnum (ConLecheX86.F2.Prove.Store.MkNNum.st_mk_nnum_meets h_nnum hgf)
    llist := LF.llist hll
    bignat := LF.bignat (ConLecheX86.F2.Prove.Store.GenChunkMk.st_mk_bignat_meets_f2 h_bignat hgv)
    internStr := LF.internStr his
    decl := fun _ _ _ h => h.2
    payload := fun _ _ _ h => h.1.1.2.2 }

theorem makers_pv_f2 {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro] (LF : Lifts) : Makers PV := by
  obtain ⟨_, h_gv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_gen_var
  obtain ⟨_, h_ll⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_llist
  obtain ⟨_, h_is⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_intern_str
  have hgv := ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 h_gv
  exact makers_dwl_f2 (ro := ro) LF hgv (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 h_ll)
    (ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_f2 h_is
      (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_room_f2 h_gv))

theorem hint_pv_f2 {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro] (LF : Lifts) :
    ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC PV y).Meets 0
      (Kraken.Labels.label! "st_intern_str") := by
  obtain ⟨_, h_gv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_gen_var
  obtain ⟨_, h_is⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_intern_str
  exact LF.internBytes (ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_bytes_meets_f2 h_is
    (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_room_f2 h_gv))

end ConLecheX86.F2.Prove.Cap16.Makers54C16
