import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.F2.FlushCone.Cap16.PromoteInst
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets
import ConLecheX86.F2.Compose.Placed3C16.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.F1.ReaderTexts
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.GenChunkMkStr2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.Cap16 (Makers)
open ConLecheX86.F2.Prove.Cap16.Part119 (PV)

namespace ConLecheX86.F2.Prove.Cap16.Makers54C16

variable [XHost]

structure Lifts : Prop where
  nanon : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
    (mkVC2 PV (fun _ _ _ => True) (fun st _ => st.mkNAnon2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nanon")
  lzero : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
    (mkVC2 PV (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") →
    (mkVC2 PV (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkApp2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_app")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") →
    (mkVC2 PV (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLam2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") →
    (mkVC2 PV (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkForallE2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_pi")
  bvar : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
    (ConLecheX86.F2.Prove.Store.mkBVarVC PV).Meets 0 (Kraken.Labels.label! "st_mk_bvar")
  fvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
    (ConLecheX86.F2.Prove.Store.mkFVarVC PV).Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  sort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort") →
    (ConLecheX86.F2.Prove.Store.mkSortVC PV).Meets 0 (Kraken.Labels.label! "st_mk_sort")
  const : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") →
    (ConLecheX86.F2.Prove.Store.mkConstVC PV).Meets 0 (Kraken.Labels.label! "st_mk_const")
  letE : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let") →
    (ConLecheX86.F2.Prove.Store.mkLetVC PV).Meets 0 (Kraken.Labels.label! "st_mk_let")
  proj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") →
    (ConLecheX86.F2.Prove.Store.mkProjVC PV).Meets 0 (Kraken.Labels.label! "st_mk_proj")
  natLit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkNatLitVC PV lr).Meets 0 (Kraken.Labels.label! "st_mk_natlit")
  strLit : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkStrLitVC PV lr).Meets 0 (Kraken.Labels.label! "st_mk_strlit")
  byteLit : ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 (Kraken.Labels.label! "st_mk_bytelit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkByteLitVC PV lr).Meets 0 (Kraken.Labels.label! "st_mk_bytelit")
  lsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
    (ConLecheX86.F2.Prove.Store.mkLSuccVC PV).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  lmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
    (ConLecheX86.F2.Prove.Store.mkLMaxVC PV).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  limax : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") →
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC PV).Meets 0 (Kraken.Labels.label! "st_mk_limax")
  lparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") →
    (ConLecheX86.F2.Prove.Store.mkLParamVC PV).Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  nstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
    (ConLecheX86.F2.Prove.Store.mkNStrVC PV).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  nnum : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets 0 (Kraken.Labels.label! "st_mk_nnum") →
    (ConLecheX86.F2.Prove.Store.mkNNumVC PV).Meets 0 (Kraken.Labels.label! "st_mk_nnum")
  llist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") →
    ∀ hs : List (BitVec 32), (ConLecheX86.F2.Prove.Store.mkLListVC PV hs).Meets 0 (Kraken.Labels.label! "st_mk_llist")
  bignat : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 (Kraken.Labels.label! "st_mk_bignat") →
    ∀ (lr : BitVec 64) (ls : List (BitVec 64)),
      (ConLecheX86.F2.Prove.Store.mkBigNatVC PV lr ls).Meets 0 (Kraken.Labels.label! "st_mk_bignat")
  internStr : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str") →
    ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVC PV y).Meets 0 (Kraken.Labels.label! "st_intern_str")
  internBytes : ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 (Kraken.Labels.label! "st_intern_str") →
    ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC PV y).Meets 0 (Kraken.Labels.label! "st_intern_str")

theorem makers_dwl_f2 {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] (LF : Lifts)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (hll : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (his : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str")) :
    Makers PV := by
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

theorem payloadLaw_pv : ConLecheX86.F2.Prove.Cap16.Top.Meets110.PayloadLaw PV :=
  fun h => h.1.1.2.2

theorem makers_pv_f2 {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] (LF : Lifts) : Makers PV := by
  obtain ⟨_, h_gv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_gen_var
  obtain ⟨_, h_gvl⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, h_ll⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_llist
  obtain ⟨_, h_is⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_intern_str
  have hgv := ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 h_gv
  exact makers_dwl_f2 (ro := ro) LF hgv (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 h_ll (ConLecheX86.Hand.Prove.Store.GenVarLs.st_gen_var_ls_meets h_gvl))
    (ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_f2 h_is
      (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_room_f2 h_gv))

/-- **`capPromote_whole`'s `hint` at `PV`, chunk routines closed**: `st_intern_str` on any byte string, from its
placement and `st_gen_var`'s, through the lifts' `internBytes`. -/
theorem hint_pv_f2 {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] (LF : Lifts) :
    ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC PV y).Meets 0
      (Kraken.Labels.label! "st_intern_str") := by
  obtain ⟨_, h_gv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_gen_var
  obtain ⟨_, h_is⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_intern_str
  exact LF.internBytes (ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_bytes_meets_f2 h_is
    (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_room_f2 h_gv))

end ConLecheX86.F2.Prove.Cap16.Makers54C16
