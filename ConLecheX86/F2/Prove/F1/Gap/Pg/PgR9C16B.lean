import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgLineLawB
import ConLecheX86.F2.Prove.F1.PaByteValCode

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

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `pa_app`'s contract. -/
noncomputable abbrev paAppCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V .expr exprEntryF2 ConLecheX86.Prove.F1.PaApp.regs

/-- `pa_lam`'s contract. -/
noncomputable abbrev paLamCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V .expr exprEntryF2 ConLecheX86.Prove.F1.PaLam.regs

/-- `pa_pi`'s contract. -/
noncomputable abbrev paPiCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V .expr exprEntryF2 ConLecheX86.Prove.F1.PaPi.regs

/-- `pa_let`'s contract. -/
noncomputable abbrev paLetCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V .expr exprEntryF2 ConLecheX86.Prove.F1.PaLet.regs

/-- `pa_proj`'s contract. -/
noncomputable abbrev paProjCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V .expr exprEntryF2 ConLecheX86.Prove.F1.PaProj.regs

/-- `pa_sort`'s contract. -/
noncomputable abbrev paSortCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V .expr exprEntryF2 ConLecheX86.Prove.F1.PaSort.regs

/-- `pa_const`'s contract. -/
noncomputable abbrev paConstCT (V : Tables2) : Contract (Args V ExprRec) :=
  applyBCT V .expr exprEntryF2 ConLecheX86.Prove.F1.PaConst.regs ConLecheX86.Prove.F1.PaConst.buf ConLecheX86.Prove.F1.PaConst.bufOut ConLecheX86.Prove.F1.PaConst.bufAcc

/-- `pa_byteval`'s contract with the word `lr` at `S_LIT_RES`. -/
noncomputable abbrev paByteValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V ExprRec) :=
  applyBICT V .expr exprEntryF2 ConLecheX86.F2.Prove.F1.PaByteVal.regs (ConLecheX86.F2.Prove.F1.PaByteVal.buf lr) (ConLecheX86.F2.Prove.F1.PaByteVal.buf lr)
    ConLecheX86.F2.Prove.F1.PaByteVal.bufAcc (fun p => LitResOK p.st lr)

theorem wok_name_r9 {p p' : PState} {m m' : RenMap} {M : LineRec} {wi : LImg} (hk : (W cap pre).ok p wi)
    (h : RenL .name nameEntryMkF2 p m M p' m') : (W cap pre).ok p' wi := by
  obtain ⟨_, j, r', -, -, h⟩ := h
  obtain ⟨hd, hl⟩ := hk
  obtain ⟨e1, e2, e3, e4⟩ := nameEntry_keep_r9 h
  exact ⟨⟨e1 ▸ hd.1, hd.2.name h⟩, ⟨litResOK_of_flags hl.lit e2 e3, hl.lr, hl.areas, hl.sbuf, hl.cap28, hl.xle, hl.ord, hl.lw32,
    e4, hl.ib0, hl.bb64, hl.db64, hl.dcap32⟩⟩

theorem wok_level_r9 {p p' : PState} {m m' : RenMap} {M : LineRec} {wi : LImg} (hk : (W cap pre).ok p wi)
    (h : RenL .level levelEntryF2 p m M p' m') : (W cap pre).ok p' wi := by
  obtain ⟨_, j, r', -, -, h⟩ := h
  obtain ⟨hd, hl⟩ := hk
  obtain ⟨e1, e2, e3, e4⟩ := levelEntry_keep_r9 h
  exact ⟨⟨e1 ▸ hd.1, hd.2.level h⟩, ⟨litResOK_of_flags hl.lit e2 e3, hl.lr, hl.areas, hl.sbuf, hl.cap28, hl.xle, hl.ord, hl.lw32,
    e4 ▸ hl.nn0, hl.ib0, hl.bb64, hl.db64, hl.dcap32⟩⟩

theorem wok_expr_g {p p' : PState} {m m' : RenMap} {M : LineRec} {wi : LImg} (hk : (W cap pre).ok p wi)
    (h : RenL .expr exprEntryF2 p m M p' m') : (W cap pre).ok p' wi := by
  obtain ⟨_, j, r', -, -, h⟩ := h
  exact (W cap pre).keepE hk h

/-- The line's step on an expression record. -/
theorem step_expr_r9 {room : Room} {x : RArgs V cap pre} {M : LineRec} {m : RenMap} {p' : PState} {ids' : GIds}
    (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some M) (hm : m = x.q.ids.m)
    (he : RenL .expr exprEntryF2 x.p m M p' ids'.m) : StepR room x p' ids' :=
  stepR_ren hfirst hrec hm (fun _ _ _ => by simp [applyLineMF2, LineRec.placed]) he

/-- The line's step on a name record. -/
theorem step_name_r9 {room : Room} {x : RArgs V cap pre} {M : LineRec} {m : RenMap} {p' : PState} {ids' : GIds}
    (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some M) (hm : m = x.q.ids.m)
    (he : RenL .name nameEntryMkF2 x.p m M p' ids'.m) : StepR room x p' ids' :=
  stepR_ren hfirst hrec hm (fun _ _ _ => by simp [applyLineMF2, LineRec.placed]) he

/-- The line's step on a level record. -/
theorem step_level_r9 {room : Room} {x : RArgs V cap pre} {M : LineRec} {m : RenMap} {p' : PState} {ids' : GIds}
    (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some M) (hm : m = x.q.ids.m)
    (he : RenL .level levelEntryF2 x.p m M p' ids'.m) : StepR room x p' ids' :=
  stepR_ren hfirst hrec hm (fun _ _ _ => by simp [applyLineMF2, LineRec.placed]) he

omit [XHost] in
theorem natent_g {p p' : PState} {m m' : RenMap} {M : LineRec} (h : RenL natRec ConLecheX86.F2.Prove.F1.PaNatVal.natEntry p m M p' m') :
    RenL .expr exprEntryF2 p m M p' m' := by
  obtain ⟨M', j, ds, h0, h1, h2⟩ := h
  unfold natRec at h1
  unfold ConLecheX86.F2.Prove.F1.PaNatVal.natEntry at h2
  split at h2
  · exact ⟨M', j, _, h0, h1, h2⟩
  · cases h2

omit [XHost] in
/-- The maps' cells without the input's read-only pieces. -/
def IdCellsN (S : BitVec 64) (i : GIds) : SepProp := GCells S i.toIdImg i.g ∗ ConLecheX86.Hand.Prove.F1.Far.FarCells S i.F

omit [XHost] in
theorem idCells_n (S : BitVec 64) (i : GIds) : IdCells S i = (IdCellsN S i ∗ chunkCells i.cs) := by
  unfold IdCells IdCellsN; ac_rfl

omit [XHost] in
/-- The appliers' cells hold no read-only cell but the input's pieces. -/
theorem noro_acells_r9 (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (ids : GIds) {E : SepProp}
    (hE : SepProp.NoRO E) :
    SepProp.NoRO (StoreCells2 B S img ∗ (V.cells S vi ∗ (IdCellsN S ids ∗ E))) := by
  simp only [StoreCells2, HotCellsApp2, HotCells, IdCellsN, GCells, ConLecheX86.Prove.F1.Apply.IdCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.MaskScr, ConLecheX86.Hand.Prove.F1.Far.FarCells,
    ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _ |
    exact SepProp.NoRO.pointsToWords64 _ _ | exact SepProp.NoRO.memRegion _ _ | exact noro_words32_r9 _ _ | exact noro_hwords32_r9 _ _ |
    exact V.noro _ _ | exact hE | apply SepProp.NoRO.sepConj)

omit [XHost] in
/-- The input's pieces may be held twice. -/
theorem chunk_plain (cs : Chunks) : ROPlain (chunkCells cs) := by
  induction cs with
  | nil => exact ROPlain.emp
  | cons c cs ih => exact ROPlain.sepConj (ROPlain.pointsToBytesRO _ _) ih

/-- The appliers' cells of a buffer applier's pre, the buffer's lent part `L` apart. -/
def aQ_r9 {R : Type} (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ E x.r t))

omit [XHost] in
/-- A taken `je` of the dispatch: LREC word 0 is the compared code. -/
theorem kc_r9 {a : BitVec 64} {n : Nat} {lr : List (BitVec 64)} (hax : a = wd lr 0) (h : a = BitVec.ofNat 64 n)
    (hn : n < 32) : ConLecheX86.Prove.F1.wn lr 0 = n := by
  show (wd lr 0).toNat = n
  rw [← hax, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
/-- A `je` not taken: LREC word 0 is not the compared code. -/
theorem nc_r9 {a : BitVec 64} {n : Nat} {lr : List (BitVec 64)} (hax : a = wd lr 0)
    (h : (a == BitVec.ofNat 64 n) = false) (hn : n < 32) : ConLecheX86.Prove.F1.wn lr 0 ≠ n := by
  intro h0
  have e : a = BitVec.ofNat 64 n := by
    rw [hax]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h0
  simp [e] at h

end ConLecheX86.F2.Prove.F1.Gap.PgL
