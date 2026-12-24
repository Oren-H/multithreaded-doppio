import ConLecheX86.F2.Prove.F1.Gap.Pg.PgLineG
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

set_option maxRecDepth 8192 in
/-- The hand-written blocks are the reader's reading of `pg_line.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version30.fn.pg_line = code := by rfl

/-- **`pg_line` of the text**, placed anywhere in any host program, meets `pgLineG` whenever its callees meet theirs. -/
theorem pg_line_meetsG {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.pg_line k) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hhex : ConLecheX86.Hand.Prove.F1.PsHex.psHexC.Meets dc (Kraken.Labels.label! "ps_hex"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (hbool : piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (hid : psIdC.Meets dc (Kraken.Labels.label! "ps_id"))
    (hlist : idListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (hmeta : PgMeta.metaC.Meets dc (Kraken.Labels.label! "pg_meta"))
    (hind : ConLecheX86.Prove.F1.PlacedInd.pgIndC.Meets dc (Kraken.Labels.label! "pg_ind"))
    (happ : (applyG V .expr exprEntryF2 PaApp.regs).Meets dc (Kraken.Labels.label! "pa_app"))
    (hpi : (applyG V .expr exprEntryF2 PaPi.regs).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (applyG V .expr exprEntryF2 PaLam.regs).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (applyBG V .expr exprEntryF2 PaConst.regs PaConst.buf PaConst.bufOut PaConst.bufAcc).Meets dc (Kraken.Labels.label! "pa_const"))
    (hnstr : (applyBG V .name nameEntryMkF2 PaNStr.regs PaNStr.buf PaNStr.buf PaNStr.bufAcc).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (applyG V .name nameEntryMkF2 PaNNum.regs).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (applyG V .level levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (applyG V .level levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (applyG V .level levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (applyG V .level levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (applyG V .expr exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (applyG V .expr exprEntryF2 PaSort.regs).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (applyG V .expr exprEntryF2 PaLet.regs).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (applyG V .expr exprEntryF2 PaProj.regs).Meets dc (Kraken.Labels.label! "pa_proj"))
    (hnatval : ∀ lr, (applyBIG V natRec PaNatVal.natEntry PaNatVal.regs (PaNatVal.buf lr) (PaNatVal.buf lr) PaNatVal.bufAcc fun p => LitResOK p.st lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (hstrval : ∀ lr, (applyBIG V .expr exprEntryF2 PaStrVal.regs (PaStrVal.buf lr) (PaStrVal.buf lr) PaStrVal.bufAcc fun p => LitResOK p.st lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ lr, (applyBIG V .expr exprEntryF2 PaByteVal.regs (PaByteVal.buf lr) (PaByteVal.buf lr) PaByteVal.bufAcc fun p => LitResOK p.st lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true) :
    (pgLineG V (W cap pre) room).Meets (dc + 80) (Kraken.Labels.label! "pg_line") :=
  pgLine_meets_codeG (code_eq_text ▸ hk) room hdc hws hnat hstr hhex hkey hbool hid hlist hmeta hind happ hpi hlam hconst hnstr hnnum hlsucc hlmax hlimax hlparam hbvar hsort hlet hproj hnatval hstrval hbyteval hdecl hpind hroom

end ConLecheX86.F2.Prove.F1.Gap.PgL
