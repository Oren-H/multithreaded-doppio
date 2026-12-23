import ConLecheX86.F2.Prove.F1.PgLineC16TB
import ConLecheX86.F2.Prove.F1.Rn.ParseC
import X86WP.Mech.Conseq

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

theorem readR_recAt {x : RArgs V cap pre} {B S : BitVec 64} {wi : ConLecheX86.Prove.F1.PgView.LImg} {pl : LinePayload} {idx : Option (IdxKey × Nat)}
    (h : ReadR V cap pre x B S wi pl idx) :
    lineRecord (line x.L) = some (recOf pl idx) ∧ (recOf pl idx).placed x.first = true ∧
      ConLecheX86.Prove.F1.Rn.RecAt x.base x.L wi pl idx ∧
      POK V (W cap pre) x.p (ConLecheX86.F2.Prove.F1.Rn.withWi V x.q wi) ∧
      PAcc V (W cap pre) B S (ConLecheX86.F2.Prove.F1.Rn.withWi V x.q wi) ∧ LKeepCB x.q.wi wi :=
  ⟨h.1, h.2.1, ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1.2.2.2.lr, h.2.2.2.2.2.2.1.2.2.2.areas⟩,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- **`pg_line` called with `esi = first + 2` only reads**: it meets `pgReadCT` on every host that holds its code, at every
placement `k`, with reservation
`dc + 80`, whenever its callees meet their contracts with reservation `dc`. -/
theorem pgLine_reads_code' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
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
  refine Contract.Meets.refine (pgLine_meets_codeRT' hk room hdc hws hnat hstr hhex hkey hbool hlist hmeta hind happ hpi
    hlam hconst hnstr hnnum hlsucc hlmax hlimax hlparam hbvar hsort hlet hproj hnatval hstrval hbyteval hdecl hpind hroom)
    (fun x t m R hargs hacc hm => ⟨⟨x, true⟩, SepProp.emp, by rw [sepConj_emp]; exact entails_refl _, hargs, hacc, fun s => ?_, fun _ h => h,
      fun _ _ h => h⟩)
  rw [sepConj_emp]
  exact Entails.sepExists_elim fun wi => Entails.sepExists_elim fun pl => Entails.sepExists_elim fun idx =>
    SepProp.pure_elim fun h => Entails.sepExists_right wi (Entails.sepExists_right pl (Entails.sepExists_right idx
      (SepProp.pure_intro (readR_recAt h))))

end ConLecheX86.F2.Prove.F1.PgLineC16B.Twin
