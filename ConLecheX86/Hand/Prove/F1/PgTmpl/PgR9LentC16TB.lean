import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.F2.Prove.F1.PaNatVal
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.F2.Prove.F1.ApplyBI
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.PaConst
import ConLecheX86.F2.Prove.F1.PaLIMax
import ConLecheX86.F2.Prove.F1.PaLMax
import ConLecheX86.F2.Prove.F1.PaLParam
import ConLecheX86.F2.Prove.F1.PaLSucc
import ConLecheX86.F2.Prove.F1.PaLam
import ConLecheX86.F2.Prove.F1.PaLet
import ConLecheX86.F2.Prove.F1.PaNNum
import ConLecheX86.F2.Prove.F1.PaNStr
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F1.PaProj
import ConLecheX86.F2.Prove.F1.PaSort
import ConLecheX86.F2.Prove.F1.PaStrVal
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PiKey
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.SkipWs
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (applyCT applyBCT applyBICT)

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16 ConLecheX86.Prove.F1.PgLineC16.Twin
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} [XHost]

/-- `PaNNum.paNNumC` at the twin. -/
noncomputable abbrev paNNumCT (V : Tables2) : Contract (Args V NameRec) := applyCT V nameEntryMkF2 PaNNum.regs

/-- `PaNStr.paNStrC` at the twin. -/
noncomputable abbrev paNStrCT (V : Tables2) : Contract (Args V NameRec) :=
  applyBCT V nameEntryMkF2 PaNStr.regs PaNStr.buf PaNStr.buf PaNStr.bufAcc

/-- `PaNatVal.paNatValC` at the twin. -/
noncomputable abbrev paNatValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V (List UInt8)) :=
  applyBICT V ConLecheX86.F2.Prove.F1.PaNatVal.natEntry PaNatVal.regs (PaNatVal.buf lr) (PaNatVal.buf lr) PaNatVal.bufAcc
    (fun p => LitResOK p.st lr)

/-- `PaStrVal.paStrValC` at the twin. -/
noncomputable abbrev paStrValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V ExprRec) :=
  applyBICT V exprEntryF2 PaStrVal.regs (PaStrVal.buf lr) (PaStrVal.buf lr) PaStrVal.bufAcc
    (fun p => LitResOK p.st lr)

/-! ## 2. The two wrapper posts, one conjunct longer -/

/-- `aQ'_r9` at the twin: what the caller keeps of an interning buffer applier's post
(`applyBICT`). `IdKeep` comes AFTER `inv p'`, so the nine components stand in `applyBICT`'s order. -/
def aQ'_r9' {R : Type} (entry : PState → Nat → R → Except Exit PState) (inv : PState → Prop)
    (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      inv p' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ E x.r t)))

/-- `aQB'_r9` at the twin: what the caller keeps of a buffer applier's post (`applyBCT`).
`IdKeep` is the EIGHTH conjunct, after `IdAcc ids'`, in `applyBCT`'s order. -/
def aQB'_r9' {R : Type} (entry : PState → Nat → R → Except Exit PState)
    (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ E x.r t)))

theorem lend_bic_r9' {R : Type} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}
    {B : R → MachineData → SepProp} {bacc : R → MachineData → Prop} {inv : PState → Prop}
    {O L E : R → MachineData → SepProp} {d : Nat} {e : Int64}
    (hc : (applyBICT V entry regs B B bacc inv).Meets d e)
    (hB : ∀ r t, B r t = (L r t ∗ E r t)) (hL : ∀ r t, Lends (O r t) (L r t)) (hE : ∀ r t, SepProp.NoRO (E r t)) :
    (lendC (applyBICT V entry regs B B bacc inv) (fun x t => O x.r t) (aQ_r9 E) (aQ'_r9' entry inv E)).Meets d e :=
  meets_lend hc _ (fun x t => L x.r t) _ _ (fun x t => hL x.r t)
    (fun x t => by
      simp only [applyBICT, aQ_r9, hB]
      exact Entails.of_eq (by ac_rfl))
    (fun x t s => by
      simp only [applyBICT, aQ'_r9', hB]
      exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
        Lend.post_sepExists fun _ => post_r9)
    (fun x t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_acells_r9 _ _ _ _ _ (hE _ _)))

/-- `lend_bc_r9` at the twin. -/
theorem lend_bc_r9' {R : Type} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}
    {B : R → MachineData → SepProp} {bacc : R → MachineData → Prop}
    {O L E : R → MachineData → SepProp} {d : Nat} {e : Int64}
    (hc : (applyBCT V entry regs B B bacc).Meets d e)
    (hB : ∀ r t, B r t = (L r t ∗ E r t)) (hL : ∀ r t, Lends (O r t) (L r t)) (hE : ∀ r t, SepProp.NoRO (E r t)) :
    (lendC (applyBCT V entry regs B B bacc) (fun x t => O x.r t) (aQ_r9 E) (aQB'_r9' entry E)).Meets d e :=
  meets_lend hc _ (fun x t => L x.r t) _ _ (fun x t => hL x.r t)
    (fun x t => by
      simp only [applyBCT, aQ_r9, hB]
      exact Entails.of_eq (by ac_rfl))
    (fun x t s => by
      simp only [applyBCT, aQB'_r9', hB]
      exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
        Lend.post_sepExists fun _ => post_r9)
    (fun x t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_acells_r9 _ _ _ _ _ (hE _ _)))

/-! ## 4. The three lent forms the arms call -/

/-- `hsv_r9` at the twin: `pa_strval` behind its lent buffer. -/
theorem hsv_r9' {dc : Nat} (lr : BitVec 64)
    (h : (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval")) :
    (lendC (paStrValCT V lr) (fun x t => svO_r9 x.r t) (aQ_r9 (svE_r9 lr))
      (aQ'_r9' exprEntryF2 (fun p => LitResOK p.st lr) (svE_r9 lr))).Meets dc
      (Kraken.Labels.label! "pa_strval") :=
  lend_bic_r9' h (sv_split_r9 lr) sv_lends_r9 (sv_noro_r9 lr)

/-- `hnv_r9` at the twin: `pa_natval` behind its lent buffer. -/
theorem hnv_r9' {dc : Nat} (lr : BitVec 64)
    (h : (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval")) :
    (lendC (paNatValCT V lr) (fun x t => t.regs.rsi.toBitVec ↦ₛ PaNatVal.Bs x.r)
      (aQ_r9 (fun _ t => LitCell t.regs.r14.toBitVec lr))
      (aQ'_r9' ConLecheX86.F2.Prove.F1.PaNatVal.natEntry (fun p => LitResOK p.st lr)
        (fun _ t => LitCell t.regs.r14.toBitVec lr))).Meets dc
      (Kraken.Labels.label! "pa_natval") :=
  lend_bic_r9' (O := fun ds t => t.regs.rsi.toBitVec ↦ₛ PaNatVal.Bs ds) h (nv_split_r9 lr)
    (fun _ _ => lends_bytes_r9 _ _) (fun _ _ => SepProp.NoRO.pointsTo64 _ _)

/-- `hns_r9` at the twin: `pa_nstr` behind its lent buffer. -/
theorem hns_r9' {dc : Nat} (h : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr")) :
    (lendC (paNStrCT V) (fun x t => nsO_r9 x.r t) (aQ_r9 (fun _ _ => emp))
      (aQB'_r9' nameEntryMkF2 (fun _ _ => emp))).Meets dc (Kraken.Labels.label! "pa_nstr") :=
  lend_bc_r9' (E := fun _ _ => emp) h ns_split_r9 ns_lends_r9 (fun _ _ => SepProp.NoRO.emp)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
