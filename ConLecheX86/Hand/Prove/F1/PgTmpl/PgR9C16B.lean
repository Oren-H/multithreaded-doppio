import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.F2.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F1.PaLam
import ConLecheX86.F2.Prove.F1.PaConst
import ConLecheX86.F2.Prove.F1.PaNStr
import ConLecheX86.F2.Prove.F1.PaNNum
import ConLecheX86.F2.Prove.F1.PaLSucc
import ConLecheX86.F2.Prove.F1.PaLMax
import ConLecheX86.F2.Prove.F1.PaLIMax
import ConLecheX86.F2.Prove.F1.PaLParam
import ConLecheX86.F2.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.PaSort
import ConLecheX86.F2.Prove.F1.PaLet
import ConLecheX86.F2.Prove.F1.PaProj
import ConLecheX86.F2.Prove.F1.PaNatVal
import ConLecheX86.F2.Prove.F1.PaStrVal
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.F2.Prove.F1.ApplyBI
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PiKey
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.SkipWs
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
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
import ConLecheX86.F2.Gen.HideBV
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

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

theorem any_absorb_r9 {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r9 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r9 " ident : tactic
macro_rules
  | `(tactic| xdrop_r9 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r9 $h; xdrop_r9 h'))

theorem bind_ok_r9 {α β : Type} {e : Except Exit α} {f : α → Except Exit β} {b : β} (h : (e >>= f) = .ok b) :
    ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A name line keeps the declaration records and the store's two literal flags. -/
theorem nameEntry_keep_r9 {p p' : PState} {i : Nat} {r : NameRec} (h : nameEntryMkF2 p i r = .ok p') :
    p'.decls = p.decls ∧ p'.st.natRes = p.st.natRes ∧ p'.st.strRes = p.st.strRes ∧ 0 < p'.names.size := by
  cases r with
  | str q s =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i x1 hx1
    split at h
    · cases h
    rename_i x2 hx2
    cases h
    have h1 := liftO_intern_litFlags hx1
    have h2 := liftO_flags intern2_litFlags hx2
    exact ⟨rfl, h2.1.trans h1.1, h2.2.trans h1.2, by simp⟩
  | num q k =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i x1 hx1
    cases h
    have h1 := liftO_flags intern2_litFlags hx1
    exact ⟨rfl, h1.1, h1.2, by simp⟩

/-- A level line keeps the declaration records and the store's two literal flags. -/
theorem levelEntry_keep_r9 {p p' : PState} {i : Nat} {r : LevelRec} (h : levelEntryF2 p i r = .ok p') :
    p'.decls = p.decls ∧ p'.st.natRes = p.st.natRes ∧ p'.st.strRes = p.st.strRes ∧ p'.names = p.names := by
  unfold levelEntryF2 at h
  obtain ⟨_, -, h⟩ := bind_ok_r9 h
  cases r <;> simp only at h <;> obtain ⟨_, -, h⟩ := bind_ok_r9 h <;>
    first
    | (obtain ⟨⟨hh, st₁⟩, he, h⟩ := bind_ok_r9 h; cases h
       exact ⟨rfl, (liftO_flags intern2_litFlags he).1, (liftO_flags intern2_litFlags he).2, rfl⟩)
    | (obtain ⟨_, -, h⟩ := bind_ok_r9 h; obtain ⟨⟨hh, st₁⟩, he, h⟩ := bind_ok_r9 h; cases h
       exact ⟨rfl, (liftO_flags intern2_litFlags he).1, (liftO_flags intern2_litFlags he).2, rfl⟩)

theorem idx_some_r9 {idx : Option (IdxKey × Nat)} (h : idxCode idx ≠ 0) : idx.isSome = true := by
  rcases idx with _ | ⟨_, _⟩ <;> simp_all [idxCode]

/-! ### The payload of a code -/

theorem pl_c1_r9 {pl : LinePayload} (h : plCode pl = 1) : ∃ q s, pl = .name (.str q s) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c2_r9 {pl : LinePayload} (h : plCode pl = 2) : ∃ q k, pl = .name (.num q k) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c3_r9 {pl : LinePayload} (h : plCode pl = 3) : ∃ u, pl = .level (.succ u) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c4_r9 {pl : LinePayload} (h : plCode pl = 4) : ∃ a b, pl = .level (.max a b) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c5_r9 {pl : LinePayload} (h : plCode pl = 5) : ∃ a b, pl = .level (.imax a b) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c6_r9 {pl : LinePayload} (h : plCode pl = 6) : ∃ n, pl = .level (.param n) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c7_r9 {pl : LinePayload} (h : plCode pl = 7) : ∃ k, pl = .expr (.bvar k) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c8_r9 {pl : LinePayload} (h : plCode pl = 8) : ∃ u, pl = .expr (.sort u) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c9_r9 {pl : LinePayload} (h : plCode pl = 9) : ∃ n us, pl = .expr (.const n us) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c10_r9 {pl : LinePayload} (h : plCode pl = 10) : ∃ f a, pl = .expr (.app f a) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c11_r9 {pl : LinePayload} (h : plCode pl = 11) : ∃ n bi t b, pl = .expr (.lam n bi t b) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c12_r9 {pl : LinePayload} (h : plCode pl = 12) : ∃ n bi t b, pl = .expr (.forallE n bi t b) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c13_r9 {pl : LinePayload} (h : plCode pl = 13) :
    ∃ n t v b nd, pl = .expr (.letE n t v b nd) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c14_r9 {pl : LinePayload} (h : plCode pl = 14) : ∃ tn i s, pl = .expr (.proj tn i s) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c15_r9 {pl : LinePayload} (h : plCode pl = 15) : ∃ n, pl = .expr (.natVal n) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]
theorem pl_c16_r9 {pl : LinePayload} (h : plCode pl = 16) : ∃ s, pl = .expr (.strVal s) := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]

theorem plAt_code_r9 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {pl : LinePayload} (h : PlAt base L wi lr pl) : ConLecheX86.Prove.F1.wn lr 0 = plCode pl :=
  plAt_code_pj h

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The line reader's cells of the view. -/
theorem wcells_r9 (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r9 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (_hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in

theorem sat_open4_r9 {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (C a b c d ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

theorem wpS_open4_r9 {α β γ δ : Type} {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS pr Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS pr Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4_r9 hm; h a b c d hφ m hm'

theorem wok_name_r9 {p p' : PState} {i : Nat} {r : NameRec} {wi : LImg} (hk : (W cap pre).ok p wi)
    (h : nameEntryMkF2 p i r = .ok p') : (W cap pre).ok p' wi := by
  obtain ⟨hd, hl⟩ := hk
  obtain ⟨e1, e2, e3, e4⟩ := nameEntry_keep_r9 h
  exact ⟨e1 ▸ hd, ⟨litResOK_of_flags hl.lit e2 e3, hl.lr, hl.areas, hl.sbuf, hl.cap28, hl.xle, hl.ord, hl.lw32,
    e4, hl.ib0, hl.bb64, hl.db64, hl.dcap32⟩⟩

theorem wok_level_r9 {p p' : PState} {i : Nat} {r : LevelRec} {wi : LImg} (hk : (W cap pre).ok p wi)
    (h : levelEntryF2 p i r = .ok p') : (W cap pre).ok p' wi := by
  obtain ⟨hd, hl⟩ := hk
  obtain ⟨e1, e2, e3, e4⟩ := levelEntry_keep_r9 h
  exact ⟨e1 ▸ hd, ⟨litResOK_of_flags hl.lit e2 e3, hl.lr, hl.areas, hl.sbuf, hl.cap28, hl.xle, hl.ord, hl.lw32,
    e4 ▸ hl.nn0, hl.ib0, hl.bb64, hl.db64, hl.dcap32⟩⟩

/-- The line's step on an expression record. -/
theorem step_expr_r9 {room : Room} {x : RArgs V cap pre} {g : LS} {r : ExprRec} {p' : PState}
    (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some (recOf g.pl g.idx)) (hpl : g.pl = .expr r)
    (he : exprEntryF2 x.p (idxVal g.idx) r = .ok p') : StepR room x p' := by
  have h1 : recOf g.pl g.idx = .expr (idxVal g.idx) r := by rw [hpl]; rfl
  refine ⟨(x.fl_zero hfirst).2, ?_⟩
  rw [(x.fl_zero hfirst).1]
  simp only [stepOf, Bool.false_eq_true, ↓reduceIte, lineStep, hrec, h1, applyLineMF2, LineRec.placed]
  simpa using he

/-- The line's step on a name record. -/
theorem step_name_r9 {room : Room} {x : RArgs V cap pre} {g : LS} {r : NameRec} {p' : PState}
    (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some (recOf g.pl g.idx)) (hpl : g.pl = .name r)
    (he : nameEntryMkF2 x.p (idxVal g.idx) r = .ok p') : StepR room x p' := by
  have h1 : recOf g.pl g.idx = .name (idxVal g.idx) r := by rw [hpl]; rfl
  refine ⟨(x.fl_zero hfirst).2, ?_⟩
  rw [(x.fl_zero hfirst).1]
  simp only [stepOf, Bool.false_eq_true, ↓reduceIte, lineStep, hrec, h1, applyLineMF2, LineRec.placed]
  simpa using he

/-- The line's step on a level record. -/
theorem step_level_r9 {room : Room} {x : RArgs V cap pre} {g : LS} {r : LevelRec} {p' : PState}
    (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some (recOf g.pl g.idx)) (hpl : g.pl = .level r)
    (he : levelEntryF2 x.p (idxVal g.idx) r = .ok p') : StepR room x p' := by
  have h1 : recOf g.pl g.idx = .level (idxVal g.idx) r := by rw [hpl]; rfl
  refine ⟨(x.fl_zero hfirst).2, ?_⟩
  rw [(x.fl_zero hfirst).1]
  simp only [stepOf, Bool.false_eq_true, ↓reduceIte, lineStep, hrec, h1, applyLineMF2, LineRec.placed]
  simpa using he

/-! ## The regions -/

/-! ## Lending a read-write string buffer read-only to an applier -/

omit [XHost] in
theorem noro_words32_r9 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem noro_hwords32_r9 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
/-- The appliers' cells hold no read-only cell. -/
theorem noro_acells_r9 (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (ids : IdImg) {E : SepProp}
    (hE : SepProp.NoRO E) :
    SepProp.NoRO (StoreCells2 B S img ∗ (V.cells S vi ∗ (IdCells S ids ∗ E))) := by
  simp only [StoreCells2, HotCellsApp2, HotCells, IdCells]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _ |
    exact SepProp.NoRO.pointsToWords64 _ _ | exact noro_words32_r9 _ _ | exact noro_hwords32_r9 _ _ |
    exact V.noro _ _ | exact hE | apply SepProp.NoRO.sepConj)

/-- The appliers' cells of a buffer applier's pre, the buffer's lent part `L` apart. -/
def aQ_r9 {R : Type} (E : R → MachineData → SepProp) (x : Args V R) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ E x.r t))

omit [XHost] in
theorem post_r9 {φ : Prop} {A B C L E : SepProp} :
    ⌜φ⌝ ∗ (A ∗ (B ∗ (C ∗ (L ∗ E)))) ⊢ (⌜φ⌝ ∗ (A ∗ (B ∗ (C ∗ E)))) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  have e : (A ∗ (B ∗ (C ∗ (L ∗ E)))) = ((A ∗ (B ∗ (C ∗ E))) ∗ L) := by ac_rfl
  rw [e]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

omit [XHost] in
theorem lends_bytes_r9 (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ₛ bs) (a ↦ᵣ bs) :=
  fun h hh => Lends.pointsToBytes a bs (pointsToBytes_length hh) h hh

/-! ### The three string appliers' parts -/

/-- `pa_strval`'s buffer: the bytes (lent part) -/
def svL_r9 : ExprRec → MachineData → SepProp
  | .strVal x, t => t.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes x).map UInt8.toBitVec)
  | _, _ => emp
def svO_r9 : ExprRec → MachineData → SepProp
  | .strVal x, t => t.regs.rsi.toBitVec ↦ₛ ((utf8Bytes x).map UInt8.toBitVec)
  | _, _ => emp
def svE_r9 (lr : BitVec 64) : ExprRec → MachineData → SepProp
  | .strVal _, t => LitCell t.regs.r14.toBitVec lr
  | _, _ => emp

omit [XHost] in
theorem sv_split_r9 (lr : BitVec 64) (r : ExprRec) (t : MachineData) :
    PaStrVal.buf lr r t = (svL_r9 r t ∗ svE_r9 lr r t) := by
  cases r <;> simp only [PaStrVal.buf, svL_r9, svE_r9, sepConj_emp]

omit [XHost] in
theorem sv_lends_r9 (r : ExprRec) (t : MachineData) : Lends (svO_r9 r t) (svL_r9 r t) := by
  cases r <;> first | exact Lends.emp | exact lends_bytes_r9 _ _

omit [XHost] in
theorem sv_noro_r9 (lr : BitVec 64) (r : ExprRec) (t : MachineData) : SepProp.NoRO (svE_r9 lr r t) := by
  cases r <;> first | exact SepProp.NoRO.emp | exact SepProp.NoRO.pointsTo64 _ _

omit [XHost] in
theorem nv_split_r9 (lr : BitVec 64) (ds : List UInt8) (t : MachineData) :
    PaNatVal.buf lr ds t = ((t.regs.rsi.toBitVec ↦ᵣ PaNatVal.Bs ds) ∗ LitCell t.regs.r14.toBitVec lr) := by
  rw [PaNatVal.buf]

def nsO_r9 : NameRec → MachineData → SepProp
  | .str _ x, t => t.regs.rdx.toBitVec ↦ₛ ((utf8Bytes x).map UInt8.toBitVec)
  | _, _ => emp

omit [XHost] in
theorem ns_split_r9 (r : NameRec) (t : MachineData) : PaNStr.buf r t = (PaNStr.buf r t ∗ emp) := by
  rw [sepConj_emp]

omit [XHost] in
theorem ns_lends_r9 (r : NameRec) (t : MachineData) : Lends (nsO_r9 r t) (PaNStr.buf r t) := by
  cases r <;> first | exact Lends.emp | exact lends_bytes_r9 _ _

omit [XHost] in
theorem unbytes_r9 {X : List (BitVec 8)} {cs : List UInt8} (h : bytesU X = cs) : X = cs.map UInt8.toBitVec := by
  subst h
  induction X with
  | nil => rfl
  | cons a X ih => simp only [bytesU, List.map_cons] at ih ⊢; rw [← ih]

omit [XHost] in
theorem utf8_len_r9 (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [bytes_toList_data_pj, Array.length_toList]
  show s.toUTF8.size = _
  rw [String.toUTF8_eq_toByteArray]; rfl

omit [XHost] in
theorem utf8Bytes_r9 (s : String) : utf8Bytes s = s.toUTF8.toList := by
  rw [bytes_toList_data_pj, String.toUTF8_eq_toByteArray]; rfl

omit [XHost] in
/-- The line's lend in three parts: before the string, the string's bytes, after it. -/
theorem line_str_r9 (base : BitVec 64) (L : List (BitVec 8)) {o n : Nat} {cs : List UInt8}
    (hon : o + n ≤ L.length) (hb : bytesU ((L.drop o).take n) = cs) :
    (base ↦ᵣ L) = ((base ↦ᵣ L.take o) ∗ (((base + BitVec.ofNat 64 o) ↦ᵣ cs.map UInt8.toBitVec) ∗
      ((base + BitVec.ofNat 64 o + BitVec.ofNat 64 n) ↦ᵣ (L.drop o).drop n))) := by
  rw [← unbytes_r9 hb]
  conv => lhs; rw [← List.take_append_drop o L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left (by omega)]
  conv => lhs; rhs; rw [← List.take_append_drop n (L.drop o)]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left (by simp; omega)]

omit [XHost] in
/-- STRBUF in two parts: the string's bytes, the rest. -/
theorem sbuf_str_r9 (a : BitVec 64) (sb : List (BitVec 8)) {n : Nat} {cs : List UInt8}
    (hn : n ≤ sb.length) (hb : bytesU (sb.take n) = cs) :
    (a ↦ₛ sb) = ((a ↦ₛ cs.map UInt8.toBitVec) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ sb.drop n)) := by
  rw [← unbytes_r9 hb]
  conv => lhs; rw [← List.take_append_drop n sb]
  rw [pointsToBytes_append, List.length_take, Nat.min_eq_left hn]

omit [XHost] in
/-- The string's length fits STRBUF (of `c` bytes). -/
theorem sbuf_len_r9 {sb : List (BitVec 8)} {n c : Nat} {cs : List UInt8} (hl : sb.length = c)
    (hb : bytesU (sb.take n) = cs) (hc : cs.length = n) : n ≤ c := by
  have := congrArg List.length hb
  simp only [bytesU, List.length_map, List.length_take, hl, hc] at this
  omega

omit [XHost] in
/-- `pa_natval`'s step is the model's on a `natVal` literal. -/
theorem natent_r9 {p p' : PState} {i n : Nat} {s : String} (hd : decimalValue? s = some n)
    (h : ConLecheX86.F2.Prove.F1.PaNatVal.natEntry p i s.toUTF8.toList = .ok p') : exprEntryF2 p i (.natVal n) = .ok p' := by
  unfold ConLecheX86.F2.Prove.F1.PaNatVal.natEntry at h
  split at h
  · rw [PaNatVal.dv, (natval_digits_pj hd).2] at h; exact h
  · cases h

/-- (`wpS_open4_r9` with a lent part `O` before the existentials, as `lendC`'s post puts it) -/
theorem wpS_open4l_r9 {α β γ δ : Type} {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F O : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS pr Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ (O ∗ F))))) :
    wpS pr Q E s (Satisfies (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F))) := by
  have e : ((O ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F) =
      ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ (O ∗ F)) := by ac_rfl
  rw [e]; exact wpS_open4_r9 h

omit [XHost] in
/-- LISTBUF's words in three parts: before the slice, the slice, after it. -/
theorem lw_split_r9 (b : BitVec 64) (W : List (BitVec 64)) {o n : Nat} (hon : o + n ≤ W.length) :
    (b ↦₆₄* W) = ((b ↦₆₄* W.take o) ∗ (((b + BitVec.ofNat 64 (8 * o)) ↦₆₄* (W.drop o).take n) ∗
      ((b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * n)) ↦₆₄* (W.drop o).drop n))) := by
  conv => lhs; rw [← List.take_append_drop o W]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left (by omega)]
  conv => lhs; rhs; rw [← List.take_append_drop n (W.drop o)]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take,
    Nat.min_eq_left (by rw [List.length_drop]; omega)]

omit [XHost] in
theorem lw_join_r9 (b : BitVec 64) (W ws : List (BitVec 64)) {o n : Nat} (hon : o + n ≤ W.length)
    (hws : ws.length = n) :
    (b ↦₆₄* (W.take o ++ (ws ++ (W.drop o).drop n))) = ((b ↦₆₄* W.take o) ∗
      (((b + BitVec.ofNat 64 (8 * o)) ↦₆₄* ws) ∗
        ((b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * n)) ↦₆₄* (W.drop o).drop n))) := by
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left (by omega),
    ConLecheX86.WordArrays.pointsToWords64_append, hws]

omit [XHost] in
theorem lw_len_r9 (W ws : List (BitVec 64)) {o n : Nat} (hon : o + n ≤ W.length) (hws : ws.length = n) :
    (W.take o ++ (ws ++ (W.drop o).drop n)).length = W.length := by
  simp only [List.length_append, List.length_take, List.length_drop, hws]
  omega

omit [XHost] in
/-- `k` owned words, each of some value. -/
theorem cells_words_r9 (a : BitVec 64) (k : Nat) :
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  induction k generalizing a with
  | zero =>
    refine Entails.sepExists_right [] (Entails.pure_right rfl ?_)
    rw [cells_zero, pointsToWords64_nil]
    exact Entails.refl _
  | succ k ih =>
    rw [cells_succ]
    refine Entails.sepExists_elim fun v => ?_
    refine Entails.trans (sepConj_mono_right (ih (a + 8#64))) ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun ws => ?_
    refine Entails.sepExists_right (v :: ws) ?_
    rw [sepConj_pure_left_comm, pointsToWords64_cons]
    exact Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) (Entails.refl _)

/-- An existential in the memory assertion of a WP goal, opened. -/
theorem wpS_ex_r9 {α : Type} {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : SepProp} {P : α → SepProp} (he : M ⊢ ∃∗ a, P a)
    (h : ∀ a, wpS pr Q E s (Satisfies (P a))) : wpS pr Q E s (Satisfies M) := fun m hm => by
  obtain ⟨hp, ⟨a, ha⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h a m ⟨hp, ha, hk⟩

/-- The buffer given back by `pa_const` (`memRegion` of its words) as some words of the same count. -/
theorem wpS_words_r9 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C1 C2 C3 F : SepProp} {a : BitVec 64} {k : Nat} (hk : 8 * k ≤ 2 ^ 64)
    (h : ∀ ws : List (BitVec 64), ws.length = k →
      wpS pr Q E s (Satisfies (A ∗ B ∗ ((C1 ∗ (C2 ∗ (C3 ∗ (a ↦₆₄* ws)))) ∗ F)))) :
    wpS pr Q E s (Satisfies (A ∗ B ∗ ((C1 ∗ (C2 ∗ (C3 ∗ memRegion a (8 * k)))) ∗ F))) := by
  refine wpS_ex_r9 (P := fun ws => ⌜ws.length = k⌝ ∗ (A ∗ B ∗ ((C1 ∗ (C2 ∗ (C3 ∗ (a ↦₆₄* ws)))) ∗ F))) ?_
    (fun ws m hm => ?_)
  · rw [memRegion_cells a k hk]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (cells_words_r9 a k))))))) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    exact Entails.sepExists_elim fun ws => Entails.sepExists_right ws (Entails.of_eq (by ac_rfl))
  · obtain ⟨hp, hh, hk'⟩ := hm
    rw [pure_sepConj] at hh
    exact h ws hh.1 m ⟨hp, hh.2, hk'⟩

/-- The line reader's image with LISTBUF's words `W`. -/
def wiC_r9 (wi : LImg) (W : List (BitVec 64)) : LImg :=
  { wi with c := { wi.c with LA := { wi.c.LA with W := W } } }

omit [XHost] in
theorem xcap_wiC_r9 (wi : LImg) (W : List (BitVec 64)) : (wiC_r9 wi W).xcap = wi.xcap := rfl

omit [XHost] in
theorem lok_wiC_r9 {p : PState} {wi : LImg} {W : List (BitVec 64)} (hk : LOKc cap p wi)
    (hl : W.length = wi.c.LA.W.length) : LOKc cap p (wiC_r9 wi W) := by
  have ha := hk.areas
  unfold Obj.Cells.OK Obj.Area.OK at ha
  refine ⟨hk.lit, hk.lr, ?_, hk.sbuf, hk.cap28, hk.xle, hk.ord, ?_, hk.nn0, hk.ib0, hk.bb64, hk.db64, hk.dcap32⟩
  · unfold Obj.Cells.OK Obj.Area.OK
    simp only [wiC_r9, hl]
    exact ha
  · show W.length < 2 ^ 32
    rw [hl]; exact hk.lw32

theorem lacc_wiC_r9 {S : BitVec 64} {wi : LImg} {W : List (BitVec 64)} (ha : LAccC cap S wi)
    (hl : W.length = wi.c.LA.W.length) : LAccC cap S (wiC_r9 wi W) := by
  unfold LAccC Obj.ObjAcc Obj.Area.Acc at ha ⊢
  obtain ⟨h1, ⟨o1, o2, ⟨a1, a2⟩, o4⟩, h3⟩ := ha
  refine ⟨h1, ⟨o1, o2, ⟨?_, a2⟩, o4⟩, h3⟩
  show WrOK wi.c.LA.b (8 * W.length)
  rw [hl]; exact a1

/-- A 64-bit load of word `j` of a word list inside the memory assertion of a WP goal. -/
theorem wpS_rdw_r9 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M Fw : SepProp} {a addr : BitVec 64} {ws : List (BitVec 64)} (j : Nat)
    (hM : M ⊢ (a ↦₆₄* ws) ∗ Fw) (hj : j < ws.length) (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (h : X86WP.MemRd (Satisfies M) addr .W64 (ws.getD j 0#64) → wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := by
  refine h ?_
  subst haddr
  rw [words_cell a ws j hj, sepConj_assoc] at hM
  exact MemRd.of_pts64 hM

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

set_option hygiene false in
/-- A taken `je` of `pg_line__expr` to the cut `acall n` (in `r_expr`'s context: its names are used). -/
macro "acut_r9 " n:num : tactic => `(tactic| (
  xcut (.acall $n g)
  · exact ⟨⟨hfr, hinv, hpl, h12⟩, hdone, kc_r9 hax (by assumption) (by decide), by decide, hfirst, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · simp only [FMem, PCells, qw, wcells_r9, LCellsC_def, LCells_def]
    rw [← h14, ← h15]
    first | exact hm | xsep hm
  all_goals omega))

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
