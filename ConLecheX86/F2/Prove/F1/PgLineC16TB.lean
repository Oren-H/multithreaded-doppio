import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR1C16TB
import ConLecheX86.Hand.Prove.F1.PgTmplEntryB
import ConLecheX86.Hand.Prove.F1.PgTmplAllB
import ConLecheX86.Hand.Prove.F1.PgTmplCallC16TB
import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR2C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR4C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR5C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR6C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR6bC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR7C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR7Oend90C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR8C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR10C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16TAcallB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16TExprB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9aByteValC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgRBytevC16TB
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16B.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Hand.Prove.F1.PgTmplCode (tail_of_code)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- An object value of a kind no descriptor row has: the cut admits no state. -/
theorem r_oval_other' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t : MachineData} {vk : Nat} {g : LS} {o : OS} {j cv' : Nat} (hvk : ¬ (1 ≤ vk ∧ vk ≤ 6)) :
    (ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval vk g o j cv') := by
  intro s hpre
  simp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.cutsT] at hpre
  exact absurd ⟨hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.1⟩ hvk

/-- **`pg_line` meets `pgLineRT`**, from the regions proved in this file's imports, with the region `ohobj` as a
hypothesis (`pgLine_meets_code'` fills it with `r_ohobj'`). -/
theorem pgLine_meets_code_of' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hhex : ConLecheX86.Hand.Prove.F1.PsHex.psHexC.Meets dc (Kraken.Labels.label! "ps_hex"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (hbool : piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (hmeta : PgMeta.metaC.Meets dc (Kraken.Labels.label! "pg_meta"))
    (hind : PgInd.pgIndC.Meets dc (Kraken.Labels.label! "pg_ind"))
    (happ : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaApp.regs).Meets dc (Kraken.Labels.label! "pa_app"))
    (hpi : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaPi.regs).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaLam.regs).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (ConLecheX86.F2.Prove.Twin.applyBCT V exprEntryF2 PaConst.regs PaConst.buf PaConst.bufOut PaConst.bufAcc).Meets dc (Kraken.Labels.label! "pa_const"))
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (paNNumCT V).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaSort.regs).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaLet.regs).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaProj.regs).Meets dc (Kraken.Labels.label! "pa_proj"))
    (hnatval : ∀ lr, (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (hstrval : ∀ lr, (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true)
    (rOhobj : ∀ x R ra t g o j cv', (ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.cutsT V cap pre room dc x R ra t).Region
      ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (.ohobj g o j cv')) :
    (pgLineRT V cap pre room).Meets (dc + 80) (Kraken.Labels.label! "pg_line") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.cutsT V cap pre room dc x R ra t).runs_label
    (fun
      | .entry => r_entry' hk room dc hws x R ra t (tmpl_all hk room dc hnat hstr hbool hlist x R ra t)
          (call_nstr' room dc hnstr x R ra t) (call_nnum' room dc hnnum x R ra t) (call_const' room dc hconst x R ra t)
      | .member g => r_member' (tail_of_code hk) room dc hws hnat hkey x R ra t g
      | .payload g r cvF2 => r_payload' (tail_of_code hk) room dc hmeta x R ra t g r cvF2
      | .ind g r cvF2 => r_ind' (tail_of_code hk) room dc hind x R ra t g r cvF2
      | .nat g r cvF2 => r_nat' (tail_of_code hk) room dc hnat x R ra t g r cvF2
      | .pair g r cvF2 => r_pair' (tail_of_code hk) room dc hlist x R ra t g r cvF2
      | .qnat g r cvF2 => r_qnat' (tail_of_code hk) room dc hstr x R ra t g r cvF2
      | .strv g r cvF2 => r_strv' (tail_of_code hk) room dc hstr x R ra t g r cvF2
      | .bytev g r cvF2 => r_bytev' (tail_of_code hk) room dc hhex x R ra t g r cvF2
      | .obj g r cvF2 => r_obj' (tail_of_code hk) room dc hws x R ra t g r cvF2
      | .qdig g r cvF2 s e i => r_qdig' (tail_of_code hk) room dc x R ra t g r cvF2 s e i
      | .rdx g => r_rdx' (tail_of_code hk) room dc x R ra t g
      | .after g => r_after' (tail_of_code hk) room dc hws x R ra t g
      | .omem g o => r_omem' (tail_of_code hk) room dc hws hkey hlist x R ra t g o
      | .oval vk g o j cv' =>
        match vk with
        | 1 => r_oval1' (tail_of_code hk) room dc hnat x R ra t g o j cv'
        | 2 => r_oval2' (tail_of_code hk) room dc hbool x R ra t g o j cv'
        | 3 => r_oval3' (tail_of_code hk) room dc hlist x R ra t g o j cv'
        | 4 => r_oval4' (tail_of_code hk) room dc hstr x R ra t g o j cv'
        | 5 => r_obinfo' (tail_of_code hk) room dc hstr hkey x R ra t g o j cv'
        | 6 => r_ohints' (tail_of_code hk) room dc hstr hkey x R ra t g o j cv'
        | 0 => r_oval_other' (by omega)
        | _ + 7 => r_oval_other' (by omega)
      | .ohobj g o j cv' => rOhobj x R ra t g o j cv'
      | .ostore g o j cv' e v rv => r_ostore' (tail_of_code hk) room dc x R ra t g o j cv' e v rv
      | .oafter g o => r_oafter' (tail_of_code hk) room dc hws x R ra t g o
      | .oend g o c22 => r_oend' (tail_of_code hk) room dc x R ra t g o c22
      | .redo g str => r_redo' (tail_of_code hk) room dc hstr x R ra t g str
      | .lend g c12 => r_lend' (tail_of_code hk) room dc x R ra t g c12
      | .cls g => r_cls' (tail_of_code hk) room dc hws hdecl hroom x R ra t g
      | .bits g => r_bits' (tail_of_code hk) room dc x R ra t g
      | .hdr g => r_hdr' (tail_of_code hk) room dc x R ra t g
      | .expr g => r_expr' (tail_of_code hk) room dc hstrval x R ra t g
      | .acall kc g => r_acall' (tail_of_code hk) room dc hnatval happ hpi hlam hconst hnstr hnnum hlsucc hlmax hlimax hlparam
          hbvar hsort hlet hproj x R ra t kc g
      | .abyte g => r_abyte' (tail_of_code hk) room dc hbyteval x R ra t g
      | .aind g => r_aind' (tail_of_code hk) room dc hpind hroom x R ra t g
      | .ret q p' nx s24 => r_ret' (tail_of_code hk) room dc x R ra t q p' nx s24
      | .retR g => r_retR' (tail_of_code hk) room dc x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, hdc⟩ hmem

/-- **`pg_line` meets `pgLineRT`**, the contract of both kinds of call, on every host that holds its code, at every placement `k`, with reservation
`dc + 80`, whenever its callees meet their contracts with reservation `dc`. -/
theorem pgLine_meets_codeRT' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hhex : ConLecheX86.Hand.Prove.F1.PsHex.psHexC.Meets dc (Kraken.Labels.label! "ps_hex"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (hbool : piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (hmeta : PgMeta.metaC.Meets dc (Kraken.Labels.label! "pg_meta"))
    (hind : PgInd.pgIndC.Meets dc (Kraken.Labels.label! "pg_ind"))
    (happ : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaApp.regs).Meets dc (Kraken.Labels.label! "pa_app"))
    (hpi : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaPi.regs).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaLam.regs).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (ConLecheX86.F2.Prove.Twin.applyBCT V exprEntryF2 PaConst.regs PaConst.buf PaConst.bufOut PaConst.bufAcc).Meets dc (Kraken.Labels.label! "pa_const"))
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (paNNumCT V).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaSort.regs).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaLet.regs).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaProj.regs).Meets dc (Kraken.Labels.label! "pa_proj"))
    (hnatval : ∀ lr, (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (hstrval : ∀ lr, (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true) :
    (pgLineRT V cap pre room).Meets (dc + 80) (Kraken.Labels.label! "pg_line") :=
  pgLine_meets_code_of' hk room hdc hws hnat hstr hhex hkey hbool hlist hmeta hind happ hpi hlam hconst hnstr hnnum
    hlsucc hlmax hlimax hlparam hbvar hsort hlet hproj hnatval hstrval hbyteval hdecl hpind hroom
    (fun x R ra t g o j cv' => r_ohobj' (tail_of_code hk) room dc hws hnat hkey x R ra t g o j cv')

/-- **`pg_line` meets `pgLineCT`** on every host that holds its code, at every placement `k`, with reservation
`dc + 80`, whenever its callees meet their contracts with reservation `dc`. -/
theorem pgLine_meets_code' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hhex : ConLecheX86.Hand.Prove.F1.PsHex.psHexC.Meets dc (Kraken.Labels.label! "ps_hex"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (hbool : piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (hmeta : PgMeta.metaC.Meets dc (Kraken.Labels.label! "pg_meta"))
    (hind : PgInd.pgIndC.Meets dc (Kraken.Labels.label! "pg_ind"))
    (happ : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaApp.regs).Meets dc (Kraken.Labels.label! "pa_app"))
    (hpi : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaPi.regs).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaLam.regs).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (ConLecheX86.F2.Prove.Twin.applyBCT V exprEntryF2 PaConst.regs PaConst.buf PaConst.bufOut PaConst.bufAcc).Meets dc (Kraken.Labels.label! "pa_const"))
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (paNNumCT V).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaSort.regs).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaLet.regs).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 PaProj.regs).Meets dc (Kraken.Labels.label! "pa_proj"))
    (hnatval : ∀ lr, (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (hstrval : ∀ lr, (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true) :
    (ConLecheX86.F2.Prove.Twin.pgLineCT V (W cap pre) room).Meets (dc + 80) (Kraken.Labels.label! "pg_line") :=
  fun x R ra t hcall hargs hacc hstk =>
    pgLine_meets_codeRT' hk room hdc hws hnat hstr hhex hkey hbool hlist hmeta hind happ hpi hlam hconst hnstr hnnum
      hlsucc hlmax hlimax hlparam hbvar hsort hlet hproj hnatval hstrval hbyteval hdecl hpind hroom
      ⟨x, false⟩ R ra t hcall hargs hacc hstk

end ConLecheX86.F2.Prove.F1.PgLineC16B.Twin
