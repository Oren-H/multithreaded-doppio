import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9LentC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9bC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9cC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9c2C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16TNStrB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9aNatValC16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16TExprB
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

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
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts
open ConLecheX86.F2.Prove.Twin (applyCT applyBCT applyBICT pgLineCT)

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- Region `acall kc` for every `kc` at the twin: the code reaches codes 1-15 (code 0 and `kc >= 16` have no
run: their pre is false; `kc < 16` is in the cut's pre). -/
theorem r_acall' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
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
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (kc : Nat) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.acall kc g) := by
  match kc with
  | 0 =>
    xenter hk
    obtain ⟨⟨-, -, hpl, -⟩, ⟨-, -, hne0, -⟩, hw0, -⟩ := hpre
    exact absurd (by rw [← plAt_code_r9 hpl]; exact hw0) hne0
  | 1 => exact r_acall_nstr' hk room dc hnstr x R ra t g
  | 2 => exact r_acall_nnum' hk room dc hnnum x R ra t g
  | 3 => exact r_acall_lsucc' hk room dc hlsucc x R ra t g
  | 4 => exact r_acall_lmax' hk room dc hlmax x R ra t g
  | 5 => exact r_acall_limax' hk room dc hlimax x R ra t g
  | 6 => exact r_acall_lparam' hk room dc hlparam x R ra t g
  | 7 => exact r_acall_bvar' hk room dc hbvar x R ra t g
  | 8 => exact r_acall_sort' hk room dc hsort x R ra t g
  | 9 => exact r_acall_const' hk room dc hconst x R ra t g
  | 10 => exact r_acall_app' hk room dc happ x R ra t g
  | 11 => exact r_acall_lam' hk room dc hlam x R ra t g
  | 12 => exact r_acall_pi' hk room dc hpi x R ra t g
  | 13 => exact r_acall_let' hk room dc hlet x R ra t g
  | 14 => exact r_acall_proj' hk room dc hproj x R ra t g
  | 15 => exact r_acall_natval' hk room dc hnatval x R ra t g
  | n + 16 =>
    xenter hk
    obtain ⟨-, -, -, hlt, -⟩ := hpre
    exact absurd hlt (by omega)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
