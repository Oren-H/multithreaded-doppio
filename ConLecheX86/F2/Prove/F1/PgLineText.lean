import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.PgLineC16TB
import ConLecheX86.F2.Prove.F1.PgLineReadC16TB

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

set_option maxRecDepth 8192 in
theorem code_eq_text : ConLecheX86.Text.Version14.fn.pg_line = ConLecheX86.Hand.Prove.F1.PgTmplCode.code := by rfl

theorem pg_line_meets' {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pg_line k) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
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
    (ConLecheX86.F2.Prove.Twin.pgLineCT V ((lineFcB cap).view pre) room).Meets (dc + 80) (Kraken.Labels.label! "pg_line") := by
  rw [code_eq_text] at hk
  exact pgLine_meets_code' hk room hdc hws hnat hstr hhex hkey hbool hlist hmeta hind happ hpi hlam hconst hnstr hnnum
    hlsucc hlmax hlimax hlparam hbvar hsort hlet hproj hnatval hstrval hbyteval hdecl hpind hroom

theorem pg_line_reads {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pg_line k) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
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
    (ConLecheX86.F2.Prove.F1.Rn.pgReadCT V cap pre).Meets (dc + 80) (Kraken.Labels.label! "pg_line") := by
  rw [code_eq_text] at hk
  exact pgLine_reads_code' hk room hdc hws hnat hstr hhex hkey hbool hlist hmeta hind happ hpi hlam hconst hnstr hnnum
    hlsucc hlmax hlimax hlparam hbvar hsort hlet hproj hnatval hstrval hbyteval hdecl hpind hroom

end ConLecheX86.F2.Prove.F1.PgLineC16B.Twin
