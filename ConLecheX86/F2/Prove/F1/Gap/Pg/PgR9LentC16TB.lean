import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR9C16B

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
open ConLecheX86.Prove.F1.PgLine hiding W
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (applyCT applyBCT applyBICT)

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16 ConLecheX86.Prove.F1.PgLineC16.Twin
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
variable {V : Tables2} [XHost]

/-- `PaNNum.paNNumC` at the twin. -/
noncomputable abbrev paNNumCT (V : Tables2) : Contract (Args V NameRec) := applyCT V .name nameEntryMkF2 PaNNum.regs

/-- `PaNStr.paNStrC` at the twin. -/
noncomputable abbrev paNStrCT (V : Tables2) : Contract (Args V NameRec) :=
  applyBCT V .name nameEntryMkF2 PaNStr.regs PaNStr.buf PaNStr.buf PaNStr.bufAcc

/-- `PaNatVal.paNatValC` at the twin. -/
noncomputable abbrev paNatValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V (List UInt8)) :=
  applyBICT V natRec ConLecheX86.F2.Prove.F1.PaNatVal.natEntry PaNatVal.regs (PaNatVal.buf lr) (PaNatVal.buf lr) PaNatVal.bufAcc
    (fun p => LitResOK p.st lr)

/-- `PaStrVal.paStrValC` at the twin. -/
noncomputable abbrev paStrValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V ExprRec) :=
  applyBICT V .expr exprEntryF2 PaStrVal.regs (PaStrVal.buf lr) (PaStrVal.buf lr) PaStrVal.bufAcc
    (fun p => LitResOK p.st lr)

def aQ'_r9' {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (inv : PState → Prop)
    (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : GIds,
    ⌜RenL mk entry x.p x.ids.m x.L p' ids'.m ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      inv p' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ E x.r t)))

def aQB'_r9' {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState)
    (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : GIds,
    ⌜RenL mk entry x.p x.ids.m x.L p' ids'.m ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ E x.r t)))

/-- The same without the input's pieces: what a lending call gives back holds no read-only cell. -/
def aQn_r9 {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (inv : PState → Prop)
    (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : GIds,
    ⌜RenL mk entry x.p x.ids.m x.L p' ids'.m ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      inv p' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCellsN t.regs.r14.toBitVec ids' ∗ E x.r t)))

def aQBn_r9 {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState)
    (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : GIds,
    ⌜RenL mk entry x.p x.ids.m x.L p' ids'.m ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCellsN t.regs.r14.toBitVec ids' ∗ E x.r t)))

omit [XHost] in
/-- `post_r9` where a read-only part `K` stands beside the kept cells: it goes with the lent form. -/
theorem post_n {φ : Prop} {A B C K L E : SepProp} : ⌜φ⌝ ∗ (A ∗ (B ∗ ((C ∗ K) ∗ (L ∗ E)))) ⊢ (⌜φ⌝ ∗ (A ∗ (B ∗ (C ∗ E)))) ∗ anyHeap := by
  have e : (A ∗ (B ∗ ((C ∗ K) ∗ (L ∗ E)))) = (A ∗ (B ∗ (C ∗ ((K ∗ L) ∗ E)))) := by ac_rfl
  rw [e]; exact post_r9

/-- **A read-only part of the caller's cells held twice around a lending call**: one copy goes with the call, the other stays in the frame and stands beside what comes back. -/
theorem lend_keep {α : Type} {c : Contract α} {O Q : α → MachineData → SepProp} {Q1 Q2 : α → MachineData → MachineData → SepProp} (F : α → SepProp) {d : Nat} {e : Int64}
    (h : (lendC c O Q Q1).Meets d e) (hp : ∀ x t, Q x t ⊢ Q x t ∗ F x) (hq : ∀ x t s, Q1 x t s ∗ F x ⊢ Q2 x t s) : (lendC c O Q Q2).Meets d e :=
  Contract.Meets.refine h fun y t _ _ ha hacc _ =>
    ⟨y, F y, by
      show O y t.noMem ∗ Q y t.noMem ⊢ (O y t.noMem ∗ Q y t.noMem) ∗ F y
      rw [sepConj_assoc]; exact sepConj_mono_right (hp y t.noMem), ha, hacc, fun s => by
      show (O y t.noMem ∗ Q1 y t.noMem s) ∗ F y ⊢ O y t.noMem ∗ Q2 y t.noMem s
      rw [sepConj_assoc]; exact sepConj_mono_right (hq y t.noMem s), fun _ h => h, fun _ _ h => h⟩

omit [XHost] in
theorem aQ_dup {R : Type} (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) : aQ_r9 E x t ⊢ aQ_r9 E x t ∗ chunkCells x.ids.cs := by
  unfold aQ_r9
  rw [idCells_n]
  have e : ∀ A B C K D : SepProp, (A ∗ (B ∗ ((C ∗ K) ∗ D))) = (K ∗ (A ∗ (B ∗ (C ∗ D)))) := fun _ _ _ _ _ => by ac_rfl
  have e2 : ∀ K X : SepProp, ((K ∗ X) ∗ K) = ((K ∗ K) ∗ X) := fun _ _ => by ac_rfl
  rw [e, e2]
  exact sepConj_mono_left (Lend.dup (chunk_plain _))

theorem lend_bic_r9' {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}
    {B : R → MachineData → SepProp} {bacc : R → MachineData → Prop} {inv : PState → Prop}
    {O L E : R → MachineData → SepProp} {d : Nat} {e : Int64}
    (hc : (applyBICT V mk entry regs B B bacc inv).Meets d e)
    (hB : ∀ r t, B r t = (L r t ∗ E r t)) (hL : ∀ r t, Lends (O r t) (L r t)) (hE : ∀ r t, SepProp.NoRO (E r t)) :
    (lendC (applyBICT V mk entry regs B B bacc inv) (fun x t => O x.r t) (aQ_r9 E) (aQ'_r9' mk entry inv E)).Meets d e :=
  lend_keep (Q1 := aQn_r9 mk entry inv E) (fun x => chunkCells x.ids.cs) (meets_lend hc _ (fun x t => L x.r t) _ _ (fun x t => hL x.r t)
    (fun x t => by
      simp only [applyBICT, aQ_r9, hB]
      exact Entails.of_eq (by ac_rfl))
    (fun x t s => by
      simp only [applyBICT, aQn_r9, hB, idCells_n]
      exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
        Lend.post_sepExists fun _ => post_n)
    (fun x t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_acells_r9 _ _ _ _ _ (hE _ _))))
    (aQ_dup E) (fun x t s => by
      simp only [aQn_r9, aQ'_r9', sepExists_sepConj]
      refine sepExists_elim fun p' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ids' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun hφ => ?_
      refine Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ids' (Entails.pure_right hφ ?_))))
      rw [idCells_n, hφ.2.2.2.2.2.2.2.2.2.1]
      exact Entails.of_eq (by ac_rfl))

theorem lend_bc_r9' {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}
    {B : R → MachineData → SepProp} {bacc : R → MachineData → Prop}
    {O L E : R → MachineData → SepProp} {d : Nat} {e : Int64}
    (hc : (applyBCT V mk entry regs B B bacc).Meets d e)
    (hB : ∀ r t, B r t = (L r t ∗ E r t)) (hL : ∀ r t, Lends (O r t) (L r t)) (hE : ∀ r t, SepProp.NoRO (E r t)) :
    (lendC (applyBCT V mk entry regs B B bacc) (fun x t => O x.r t) (aQ_r9 E) (aQB'_r9' mk entry E)).Meets d e :=
  lend_keep (Q1 := aQBn_r9 mk entry E) (fun x => chunkCells x.ids.cs) (meets_lend hc _ (fun x t => L x.r t) _ _ (fun x t => hL x.r t)
    (fun x t => by
      simp only [applyBCT, aQ_r9, hB]
      exact Entails.of_eq (by ac_rfl))
    (fun x t s => by
      simp only [applyBCT, aQBn_r9, hB, idCells_n]
      exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
        Lend.post_sepExists fun _ => post_n)
    (fun x t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_acells_r9 _ _ _ _ _ (hE _ _))))
    (aQ_dup E) (fun x t s => by
      simp only [aQBn_r9, aQB'_r9', sepExists_sepConj]
      refine sepExists_elim fun p' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ids' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun hφ => ?_
      refine Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ids' (Entails.pure_right hφ ?_))))
      rw [idCells_n, hφ.2.2.2.2.2.2.2.2.1]
      exact Entails.of_eq (by ac_rfl))

theorem hsv_r9' {dc : Nat} (lr : BitVec 64)
    (h : (paStrValCT V lr).Meets dc (Kraken.Labels.label! "pa_strval")) :
    (lendC (paStrValCT V lr) (fun x t => svO_r9 x.r t) (aQ_r9 (svE_r9 lr))
      (aQ'_r9' .expr exprEntryF2 (fun p => LitResOK p.st lr) (svE_r9 lr))).Meets dc
      (Kraken.Labels.label! "pa_strval") :=
  lend_bic_r9' h (sv_split_r9 lr) sv_lends_r9 (sv_noro_r9 lr)

theorem hnv_r9' {dc : Nat} (lr : BitVec 64)
    (h : (paNatValCT V lr).Meets dc (Kraken.Labels.label! "pa_natval")) :
    (lendC (paNatValCT V lr) (fun x t => t.regs.rsi.toBitVec ↦ₛ PaNatVal.Bs x.r)
      (aQ_r9 (fun _ t => LitCell t.regs.r14.toBitVec lr))
      (aQ'_r9' natRec ConLecheX86.F2.Prove.F1.PaNatVal.natEntry (fun p => LitResOK p.st lr)
        (fun _ t => LitCell t.regs.r14.toBitVec lr))).Meets dc
      (Kraken.Labels.label! "pa_natval") :=
  lend_bic_r9' (O := fun ds t => t.regs.rsi.toBitVec ↦ₛ PaNatVal.Bs ds) h (nv_split_r9 lr)
    (fun _ _ => lends_bytes_r9 _ _) (fun _ _ => SepProp.NoRO.pointsTo64 _ _)

theorem hns_r9' {dc : Nat} (h : (paNStrCT V).Meets dc (Kraken.Labels.label! "pa_nstr")) :
    (lendC (paNStrCT V) (fun x t => nsO_r9 x.r t) (aQ_r9 (fun _ _ => emp))
      (aQB'_r9' .name nameEntryMkF2 (fun _ _ => emp))).Meets dc (Kraken.Labels.label! "pa_nstr") :=
  lend_bc_r9' (E := fun _ _ => emp) h ns_split_r9 ns_lends_r9 (fun _ _ => SepProp.NoRO.emp)

end ConLecheX86.F2.Prove.F1.Gap.PgL
