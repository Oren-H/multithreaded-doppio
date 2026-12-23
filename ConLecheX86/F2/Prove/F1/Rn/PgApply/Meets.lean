import ConLecheX86.F2.Prove.F1.Rn.PgApply.Small
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Bind
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Mid
import ConLecheX86.F2.Prove.F1.Rn.PgApply.NatVal
import ConLecheX86.F2.Prove.F1.Rn.PgApply.NStr
import ConLecheX86.F2.Prove.F1.Rn.PgApply.ByteVal
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Expr
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Ind
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Ret
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Entry
import ConLecheX86Text.Version14

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (applyCT applyBCT applyBICT)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts aLab wn

namespace ConLecheX86.F2.Prove.F1.Rn.PgApply
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB LKeepCB.refl lineFcB)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAccC LCells LCellsC LCellsC_def LCells_def LImg LImg.xcap LOKc append_push)
open ConLecheX86.Prove.F1.Rn (RecAt)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin (paNNumCT paNStrCT paNatValCT paStrValCT)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- Region `acall kc` for every `kc`: the code reaches codes 1-15 (code 0 and `kc >= 16` have no
run: their pre is false; `kc < 16` is in the cut's pre). -/
theorem r_acall {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hnatval : ∀ lr, (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (happ : (applyCT V exprEntryF2 PaApp.regs).Meets dc (Kraken.Labels.label! "pa_app"))
    (hpi : (applyCT V exprEntryF2 PaPi.regs).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (applyCT V exprEntryF2 PaLam.regs).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (applyBCT V exprEntryF2 PaConst.regs PaConst.buf PaConst.bufOut PaConst.bufAcc).Meets dc
      (Kraken.Labels.label! "pa_const"))
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (paNNumCT V).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (applyCT V levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (applyCT V levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (applyCT V levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (applyCT V levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (applyCT V exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (applyCT V exprEntryF2 PaSort.regs).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (applyCT V exprEntryF2 PaLet.regs).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (applyCT V exprEntryF2 PaProj.regs).Meets dc (Kraken.Labels.label! "pa_proj"))
    (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (kc : Nat) :
    (cuts V cap pre room dc x R ra t).Region ((pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t)
      (.acall kc) := by
  match kc with
  | 0 =>
    xenter hk
    obtain ⟨⟨-, hrecAt, -, -⟩, hw0, -⟩ := hpre
    exact absurd (by rw [← plAt_code_r9 hrecAt.words]; exact hw0) hrecAt.ne
  | 1 => exact r_nstr hk room dc hnstr x R ra t
  | 2 => exact r_nnum hk room dc hnnum x R ra t
  | 3 => exact r_lsucc hk room dc hlsucc x R ra t
  | 4 => exact r_lmax hk room dc hlmax x R ra t
  | 5 => exact r_limax hk room dc hlimax x R ra t
  | 6 => exact r_lparam hk room dc hlparam x R ra t
  | 7 => exact r_bvar hk room dc hbvar x R ra t
  | 8 => exact r_sort hk room dc hsort x R ra t
  | 9 => exact r_const hk room dc hconst x R ra t
  | 10 => exact r_app hk room dc happ x R ra t
  | 11 => exact r_lam hk room dc hlam x R ra t
  | 12 => exact r_pi hk room dc hpi x R ra t
  | 13 => exact r_let hk room dc hlet x R ra t
  | 14 => exact r_proj hk room dc hproj x R ra t
  | 15 => exact r_natval hk room dc hnatval x R ra t
  | n + 16 =>
    xenter hk
    obtain ⟨-, -, hlt, -⟩ := hpre
    exact absurd hlt (by omega)

/-- **`pg_apply` meets `pgApplyCT`** on every host that holds its code, at every placement `k`, with reservation
`dc + 16`, whenever its callees meet their contracts with reservation `dc`. -/
theorem pgApply_meets_code {k : Nat} (hk : XInfixAt code k) (room : Room) {dc : Nat} (hdc : dc + 16 < 2 ^ 64)
    (hnatval : ∀ lr, (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (happ : (applyCT V exprEntryF2 PaApp.regs).Meets dc (Kraken.Labels.label! "pa_app"))
    (hpi : (applyCT V exprEntryF2 PaPi.regs).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (applyCT V exprEntryF2 PaLam.regs).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (applyBCT V exprEntryF2 PaConst.regs PaConst.buf PaConst.bufOut PaConst.bufAcc).Meets dc
      (Kraken.Labels.label! "pa_const"))
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (paNNumCT V).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (applyCT V levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (applyCT V levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (applyCT V levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (applyCT V levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (applyCT V exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (applyCT V exprEntryF2 PaSort.regs).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (applyCT V exprEntryF2 PaLet.regs).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (applyCT V exprEntryF2 PaProj.regs).Meets dc (Kraken.Labels.label! "pa_proj"))
    (hstrval : ∀ lr, (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true) :
    (pgApplyCT V cap pre room).Meets (dc + 16) (Kraken.Labels.label! "pg_apply") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V cap pre room dc x R ra t).runs_label
    (fun
      | .entry => r_entry hk room dc hdecl hroom x R ra t
      | .expr => r_expr hk room dc hstrval x R ra t
      | .acall kc => r_acall hk room dc hnatval happ hpi hlam hconst hnstr hnnum hlsucc hlmax hlimax hlparam
          hbvar hsort hlet hproj x R ra t kc
      | .abyte => r_abyte hk room dc hbyteval x R ra t
      | .aind => r_aind hk room dc hpind hroom x R ra t
      | .ret q p' => r_ret hk room dc x R ra t q p')
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, hdc⟩ hmem

set_option maxRecDepth 8192 in
theorem code_eq_text : ConLecheX86.Text.Version14.fn.pg_apply = code := by rfl

theorem pg_apply_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pg_apply k) (room : Room) {dc : Nat}
    (hdc : dc + 16 < 2 ^ 64)
    (hnatval : ∀ lr, (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval"))
    (happ : (applyCT V exprEntryF2 PaApp.regs).Meets dc (Kraken.Labels.label! "pa_app"))
    (hpi : (applyCT V exprEntryF2 PaPi.regs).Meets dc (Kraken.Labels.label! "pa_pi"))
    (hlam : (applyCT V exprEntryF2 PaLam.regs).Meets dc (Kraken.Labels.label! "pa_lam"))
    (hconst : (applyBCT V exprEntryF2 PaConst.regs PaConst.buf PaConst.bufOut PaConst.bufAcc).Meets dc
      (Kraken.Labels.label! "pa_const"))
    (hnstr : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr"))
    (hnnum : (paNNumCT V).Meets dc (Kraken.Labels.label! "pa_nnum"))
    (hlsucc : (applyCT V levelEntryF2 PaLSucc.regs).Meets dc (Kraken.Labels.label! "pa_lsucc"))
    (hlmax : (applyCT V levelEntryF2 PaLMax.regs).Meets dc (Kraken.Labels.label! "pa_lmax"))
    (hlimax : (applyCT V levelEntryF2 PaLIMax.regs).Meets dc (Kraken.Labels.label! "pa_limax"))
    (hlparam : (applyCT V levelEntryF2 PaLParam.regs).Meets dc (Kraken.Labels.label! "pa_lparam"))
    (hbvar : (applyCT V exprEntryF2 PaBVar.regs).Meets dc (Kraken.Labels.label! "pa_bvar"))
    (hsort : (applyCT V exprEntryF2 PaSort.regs).Meets dc (Kraken.Labels.label! "pa_sort"))
    (hlet : (applyCT V exprEntryF2 PaLet.regs).Meets dc (Kraken.Labels.label! "pa_let"))
    (hproj : (applyCT V exprEntryF2 PaProj.regs).Meets dc (Kraken.Labels.label! "pa_proj"))
    (hstrval : ∀ lr, (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval"))
    (hbyteval : ∀ lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT V lr).Meets dc (Kraken.Labels.label! "pa_byteval"))
    (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (hpind : PaInd.indC.Meets dc (Kraken.Labels.label! "pa_ind"))
    (hroom : ∀ ds dh, room ds dh = true) :
    (pgApplyCT V cap pre room).Meets (dc + 16) (Kraken.Labels.label! "pg_apply") := by
  rw [code_eq_text] at hk
  exact pgApply_meets_code hk room hdc hnatval happ hpi hlam hconst hnstr hnnum hlsucc hlmax hlimax hlparam hbvar
    hsort hlet hproj hstrval hbyteval hdecl hpind hroom

end ConLecheX86.F2.Prove.F1.Rn.PgApply
