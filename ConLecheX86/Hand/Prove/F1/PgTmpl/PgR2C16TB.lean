import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.PgMeta
import ConLecheX86.Prove.F1.PgInd
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.SkipWs
import X86WP.Heap.LendContract
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## Helpers -/

/-- A load from read-only bytes inside the memory assertion of a WP goal (from `PgMetaRun.wpS_rd_mt`). -/
theorem wpS_rd_r2 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

omit [XHost] in
theorem give_mem_r2 {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_r2 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r2 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r2 " ident : tactic
macro_rules
  | `(tactic| xdrop_r2 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r2 $h; xdrop_r2 h'))

/-- A give-up at `cl_reject` from a cut state `s` of `pg_line`. -/
theorem give_r2' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem gend_r2' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
    ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2⟩, hm⟩

omit [XHost] in
/-- The lend of the line, split at an offset (from `PgMetaRun.lend_split_mt`). -/
theorem lend_split_r2 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

/-! ### Lending read-only bytes again, and `ps_str` with its base word lent -/

omit [XHost] in
/-- Read-only bytes can be lent as themselves (their read-only image is themselves). -/
theorem lends_ro_r2 (a : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    Lends (a ↦ᵣ bs) (a ↦ᵣ bs) := by
  intro h hh
  rw [pointsToBytesRO_holds hlen] at hh
  subst hh
  refine ⟨Heap.bytesK .ro a bs, Heap.empty, Heap.disjoint_empty _, (Heap.union_empty _).symm,
    Lend.Plain.of_mapped rfl, Heap.bytesK .ro a bs, (pointsToBytesRO_holds hlen).mpr rfl, ?_⟩
  have e : Lend.roImage (Heap.bytesK .ro a bs) = Heap.bytesK .ro a bs := by
    apply Heap.ext
    · funext y
      rw [Lend.roImage_phys]
      by_cases hy : (y - a).toNat < bs.length
      · simp only [Heap.bytesK, hy, ↓reduceDIte]
      · simp only [Heap.bytesK, hy, ↓reduceDIte]
    · rfl
  rw [e]
  exact ⟨fun _ _ h => h, rfl⟩

omit [XHost] in
/-- Read-only bytes of any length can be lent as themselves. -/
theorem lends_roAll_r2 (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ᵣ bs) (a ↦ᵣ bs) := by
  induction bs generalizing a with
  | nil => exact Lends.emp
  | cons b bs ih =>
    have h1 := lends_ro_r2 a [b] (by simp)
    have e1 : (a ↦ᵣ [b]) = pointsTo8RO a b := by
      show pointsTo8RO a b ∗ emp = _
      rw [sepConj_emp]
    rw [e1] at h1
    exact Lends.sepConj h1 (ih (a + 1#64))

/-- What `ps_str`'s caller lends: STRBUF's base word (read-write in `LCells`, read-only for `ps_str`), STRBUF's
size word `S + 2176` (read-write in `LCellsC`, read-only for `ps_str`), the bytes from the cursor and
`ps_str__cls`. -/
def strOwn_r2 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  ((x.S + 1616#64) ↦₆₄ x.base) ∗ ((x.S + 2176#64) ↦₆₄ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
    (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)

/-- What `ps_str`'s caller passes besides: the slot's two words and STRBUF's bytes. -/
def strQ_r2 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  (x.sl ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)

/-- What the caller keeps of `ps_str`'s post. -/
def strQ'_r2 (x : PsStrC16.StrArgs) (_ s : MachineData) : SepProp :=
  ∃∗ ptr : BitVec 64, ∃∗ buf' : List (BitVec 8),
    ⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))

/-- The `ps_str` contract with the lend of `strOwn_r2` (`meets_lend`). -/
def strLC_r2 : Contract PsStrC16.StrArgs := lendC PsStrC16.psStrC strOwn_r2 strQ_r2 strQ'_r2

theorem strL_r2 {dc : Nat} (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) :
    strLC_r2.Meets dc (Kraken.Labels.label! "ps_str") := by
  refine meets_lend hstr strOwn_r2
    (fun x _ => ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗ ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes))
    strQ_r2 strQ'_r2 ?_ ?_ ?_ ?_
  · intro x _
    exact Lends.sepConj (Lends.pointsTo64 _ _) (Lends.sepConj (Lends.pointsTo64 _ _)
      (Lends.sepConj (lends_roAll_r2 _ _) (lends_roAll_r2 _ _)))
  · intro x t
    simp only [PsStrC16.psStrC, strQ_r2]
    xent
  · intro x t s
    simp only [PsStrC16.psStrC, strQ'_r2]
    refine Lend.post_sepExists fun ptr => Lend.post_sepExists fun buf' => ?_
    exact Entails.trans (Entails.of_eq (Q := (⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))) ∗ ((x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap))) (by ac_rfl))
      (sepConj_mono_right (entails_anyHeap _))
  · intro x t s
    simp only [strQ'_r2]
    exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _)
        (SepProp.NoRO.pointsToBytes _ _))

/-! ### LREC as cells, the frame's stack, the measure -/

omit [XHost] in
/-- LREC's 12 words as cells. -/
theorem lrec12_r2 (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) :
    (a ↦₆₄* lr) = ((a ↦₆₄ wd lr 0) ∗ ((a + 8#64) ↦₆₄ wd lr 1) ∗ ((a + 16#64) ↦₆₄ wd lr 2) ∗
      ((a + 24#64) ↦₆₄ wd lr 3) ∗ ((a + 32#64) ↦₆₄ wd lr 4) ∗ ((a + 40#64) ↦₆₄ wd lr 5) ∗
      ((a + 48#64) ↦₆₄ wd lr 6) ∗ ((a + 56#64) ↦₆₄ wd lr 7) ∗ ((a + 64#64) ↦₆₄ wd lr 8) ∗
      ((a + 72#64) ↦₆₄ wd lr 9) ∗ ((a + 80#64) ↦₆₄ wd lr 10) ∗ ((a + 88#64) ↦₆₄ wd lr 11)) := by
  match lr, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ =>
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, List.getD_cons_zero,
      List.getD_cons_succ, BitVec.add_assoc, BitVec.reduceAdd]

/-- The view's cells, written out. -/
theorem wcells_r2 (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

omit [XHost] in
/-- LREC's 12 words as cells at `S + 1280 + 8 j`, the offsets folded. -/
theorem lrecS_r2 (S : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) :
    ((S + 1280#64) ↦₆₄* lr) = (((S + 1280#64) ↦₆₄ wd lr 0) ∗ ((S + 1288#64) ↦₆₄ wd lr 1) ∗
      ((S + 1296#64) ↦₆₄ wd lr 2) ∗ ((S + 1304#64) ↦₆₄ wd lr 3) ∗ ((S + 1312#64) ↦₆₄ wd lr 4) ∗
      ((S + 1320#64) ↦₆₄ wd lr 5) ∗ ((S + 1328#64) ↦₆₄ wd lr 6) ∗ ((S + 1336#64) ↦₆₄ wd lr 7) ∗
      ((S + 1344#64) ↦₆₄ wd lr 8) ∗ ((S + 1352#64) ↦₆₄ wd lr 9) ∗ ((S + 1360#64) ↦₆₄ wd lr 10) ∗
      ((S + 1368#64) ↦₆₄ wd lr 11)) := by
  rw [lrec12_r2 _ _ h]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- The callee's stack at a call from a cut of `pg_line` (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r2 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr) :
    StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- The measure goes down when the cursor moves forward (within the line). -/
theorem pm_lt_r2 {x : RArgs V cap pre} {a b rk1 rk2 : Nat} (hab : b < a) (ha : a ≤ x.L.length)
    (hrk : rk1 < 2 ^ 29) : pm V cap pre x a rk1 < pm V cap pre x b rk2 := by
  unfold pm K
  have h1 : x.L.length + 1 - a + 1 ≤ x.L.length + 1 - b := by omega
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

omit [XHost] in
/-- No LF before `c`: `c` is before the line's LF, inside `L`. -/
theorem lt_of_nolf_r2 {L : List (BitVec 8)} {c : Nat} (hLA : LineAt L) (h : 0x0A#8 ∉ L.take c) :
    c < L.length := by
  obtain ⟨⟨e, he, hlen⟩, -⟩ := hLA
  rcases Nat.lt_or_ge e c with hc | hc
  · exfalso; apply h
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h' => absurd hc h'), he]⟩
  · omega

/-- A call's post with the lend's part `O` in front of two ghost values: opened. -/
theorem wpS_open2o_r2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ C a b) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b)) ∗ F))) := by
  intro m hm
  have e0 : (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b)) ∗ F)) =
      (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ (O ∗ F))) := by ac_rfl
  rw [e0] at hm
  obtain ⟨a, b, hφ, hm'⟩ := sat_open2 hm
  have e1 : (A ∗ B ∗ (C a b ∗ (O ∗ F))) = (A ∗ B ∗ ((O ∗ C a b) ∗ F)) := by ac_rfl
  rw [e1] at hm'
  exact h a b hφ m hm'

/-! ### Line facts and the line state -/

omit [XHost] in
theorem addr_add_r2 (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem addr_one_r2 (b : BitVec 64) (x : Nat) : b + BitVec.ofNat 64 x + 1#64 = b + BitVec.ofNat 64 (x + 1) :=
  addr_add_r2 b x 1

omit [XHost] in
/-- The byte the check compared, as the list's element. -/
theorem byte_eq_r2 {L : List (BitVec 8)} {o : Nat} {b : BitVec 8} (h : o < L.length)
    (hc : wordOfBytes .W8 (List.take 1 (List.drop o L)) = b) : L[o]? = some b := by
  rw [take1_of_lt h] at hc
  have := wob8_toNat L[o]
  rw [hc] at this
  rw [List.getElem?_eq_getElem h, BitVec.eq_of_toNat_eq this.symm]

omit [XHost] in
/-- The size of a string `StrAt` places (in the line or in STRBUF) fits a word. -/
theorem strAt_size_r2 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ptr : BitVec 64} {s : String}
    (h : StrAt base L wi ptr s) (hL : L.length < 2 ^ 64) (hsb : wi.sbuf.length = cap) (hcap : cap ≤ 2 ^ 28) :
    s.utf8ByteSize < 2 ^ 64 := by
  rcases h with ⟨o, -, ho, -⟩ | ⟨-, hb⟩
  · omega
  · have h1 := congrArg List.length hb
    rw [bytes_toList_data_pj] at h1
    simp only [bytesU, List.length_map, List.length_take, hsb] at h1
    simp at h1
    omega

omit [XHost] in
/-- `ps_str` (the capped contract `PsStrC16.psStrC`) called at the opening `"` at `a` returning: con-leche's value
reader reads the string `s` up to `a + 1 + n` (`PgJson.str_step_pj` at `PsStrC16.StrRes`; its `StrOut` is
`PsStr.StrOut` of the same cursor and bytes). -/
theorem str_step_r2 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {a : Nat} {x : PsStrC16.StrArgs}
    {rax rdx ptr : BitVec 64} {buf' : List (BitVec 8)}
    (hp : x.p = base + BitVec.ofNat 64 (a + 1)) (hL : x.L = L.drop (a + 1)) (ha : a < L.length)
    (hq : L[a]? = some 0x22#8) (hnl : 0x0A#8 ∉ L.take a) (h : PsStrC16.StrRes x rax rdx ptr buf')
    (hsb : x.base = wi.sbase) (hbuf : buf' = wi.sbuf) :
    ∃ n s, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 s.utf8ByteSize ∧ 0 < n ∧
      a + 1 + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + 1 + n) ∧
      parseStringRest (line (L.drop (a + 1))) = some (s, line (L.drop (a + 1 + n))) ∧
      parseValue (line (L.drop a)) = some (.str s, line (L.drop (a + 1 + n))) ∧ StrAt base L wi ptr s := by
  obtain ⟨n, s, hout, hwh⟩ := h
  have hout' : PsStr.StrOut ⟨x.p, x.L, x.sl, x.w0, x.w1, x.S, x.base, x.buf⟩ rax rdx n s := hout
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := str_out_step_pj hL ha hq hnl hout'
  refine ⟨n, s, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rcases hwh with ⟨hptr, -, hn, -, hby⟩ | ⟨hptr, -, hby, -⟩
  · left
    refine ⟨a + 1, by rw [hptr, hp], by omega, ?_⟩
    rw [← hL]; exact hby
  · right
    exact ⟨by rw [hptr, hsb], by rw [← hbuf]; exact hby⟩

/-- LREC with words 2, 3 replaced (a string's pointer and size). -/
def set23_r2 (lr : List (BitVec 64)) (a b : BitVec 64) : List (BitVec 64) :=
  [wd lr 0, wd lr 1, a, b, wd lr 4, wd lr 5, wd lr 6, wd lr 7, wd lr 8, wd lr 9, wd lr 10, wd lr 11]

/-- The image after `ps_str` wrote LREC's words 2, 3 and STRBUF. -/
def strImg_r2 (wi : LImg) (ptr rax : BitVec 64) (buf' : List (BitVec 8)) : LImg :=
  { wi with lr := set23_r2 wi.lr ptr rax, sbuf := buf' }

/-- **LInv for a new line state** whose image differs from the old one only in LREC and STRBUF. -/
theorem linv_mk_r2 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (c' : Nat)
    (kvs' : List (String × Json)) (pl' : LinePayload) (wi' : LImg) (s16 s24 : BitVec 64)
    (hLI : LInv V cap pre x B S g) (hd : wi'.d = g.wi.d) (hok : LOKc cap x.p wi') (hacc : LAccC cap S wi')
    (hdec : decodeLineMembers kvs' none .absent = .ok (g.idx, pl'))
    (hidx : (g.idx.isSome → plCode pl' ≠ 22 → PgLine.wn wi'.lr 1 = idxVal g.idx) ∧ (g.idx = none → wd wi'.lr 1 = 0#64))
    (hc : c' < x.L.length)
    (hnl : 0x0A#8 ∉ x.L.take c') (hk : LKeepC g.wi wi' := by first | exact LKeepC.refl _ | exact ⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩)
    (hsb : wi'.sbase = g.wi.sbase := by exact rfl) :
    LInv V cap pre x B S ⟨c', kvs', g.idx, pl', wi', s16, s24⟩ := by
  obtain ⟨⟨himg, hV, hD, -⟩, ⟨hSA, hVA, hIA, hDA, -⟩, -, -, -, -, hkp⟩ := hLI
  have hD' : Decl.DeclsOK (pre ++ x.p.decls) wi'.d := by rw [hd]; exact hD
  have hDA' : Decl.DeclAcc S wi'.d := by rw [hd]; exact hDA
  exact ⟨⟨himg, hV, hD', hok⟩, ⟨hSA, hVA, hIA, hDA', hacc⟩, hdec, hidx, hc, hnl, LKeepCB.transC hkp hk ⟨congrArg (·.db) hd, congrArg (·.bb) hd, hsb⟩⟩

/-! ## LREC as twelve words -/

theorem pcells_r2 (x : RArgs V cap pre) (B S : BitVec 64) (wi : LImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S x.q.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

omit [XHost] in
theorem len12_r2 {l : List (BitVec 64)} (h : l.length = 12) :
    ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11, l = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] := by
  match l, h with
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11], _ => exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, rfl⟩

omit [XHost] in
/-- LREC's 12 cells with the base `r + 1280` as one term (the stepping tactic picks a cell at `rsi + d` only for an
atomic `rsi`). -/
theorem lrec_cells_r2 (r l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64) :
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1288#64) ↦₆₄ l1) ∗ ((r + 1296#64) ↦₆₄ l2) ∗ ((r + 1304#64) ↦₆₄ l3) ∗
      ((r + 1312#64) ↦₆₄ l4) ∗ ((r + 1320#64) ↦₆₄ l5) ∗ ((r + 1328#64) ↦₆₄ l6) ∗ ((r + 1336#64) ↦₆₄ l7) ∗
      ((r + 1344#64) ↦₆₄ l8) ∗ ((r + 1352#64) ↦₆₄ l9) ∗ ((r + 1360#64) ↦₆₄ l10) ∗ ((r + 1368#64) ↦₆₄ l11)) =
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1280#64 + 8#64) ↦₆₄ l1) ∗ ((r + 1280#64 + 16#64) ↦₆₄ l2) ∗
      ((r + 1280#64 + 24#64) ↦₆₄ l3) ∗ ((r + 1280#64 + 32#64) ↦₆₄ l4) ∗ ((r + 1280#64 + 40#64) ↦₆₄ l5) ∗
      ((r + 1280#64 + 48#64) ↦₆₄ l6) ∗ ((r + 1280#64 + 56#64) ↦₆₄ l7) ∗ ((r + 1280#64 + 64#64) ↦₆₄ l8) ∗
      ((r + 1280#64 + 72#64) ↦₆₄ l9) ∗ ((r + 1280#64 + 80#64) ↦₆₄ l10) ∗ ((r + 1280#64 + 88#64) ↦₆₄ l11)) := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- LREC's words replaced (12 of them): the image's facts kept. -/
theorem pok_lr_r2 {x : RArgs V cap pre} {p : PState} {wi : LImg} {lr' : List (BitVec 64)}
    (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12) :
    POK V (W cap pre) p (qw V cap pre x { wi with lr := lr' }) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, ⟨h4.lit, hl, h4.areas, h4.sbuf, h4.cap28, h4.xle, h4.ord, h4.lw32, h4.nn0, h4.ib0, h4.bb64, h4.db64, h4.dcap32⟩⟩

theorem pacc_lr_r2 {x : RArgs V cap pre} {B S : BitVec 64} {wi : LImg} {lr' : List (BitVec 64)}
    (h : PAcc V (W cap pre) B S (qw V cap pre x wi)) : PAcc V (W cap pre) B S (qw V cap pre x { wi with lr := lr' }) := h

omit [XHost] in
theorem xcap_lr_r2 (wi : LImg) (lr : List (BitVec 64)) : ({ wi with lr := lr } : LImg).xcap = wi.xcap := rfl

omit [XHost] in
theorem keyCode_lt_r2 (r : Nat) : keyCode r < 2 ^ 32 := by
  unfold keyCode
  have := (PgTables.keysW.getD (4 * r + 2) 0#64).isLt
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact this)

omit [XHost] in
theorem keyAct_lt_r2 (r : Nat) : keyAct r < 2 ^ 32 := by
  unfold keyAct
  exact Nat.mod_lt _ (by decide)

omit [XHost] in
/-- A payload with kind code 0 is the absent one. -/
theorem pl_absent_r2 {pl : LinePayload} (h : plCode pl = 0) : pl = .absent := by
  cases pl with
  | absent => rfl
  | header => simp [plCode] at h
  | name r => cases r <;> simp [plCode] at h
  | level r => cases r <;> simp [plCode] at h
  | expr r => cases r <;> simp [plCode] at h
  | decl d => cases d <;> simp [plCode] at h

/-- **`PayPre` after `pg_line__payload`'s store of the key's code into LREC word 0.** -/
theorem paypre_mk_r2 {dc : Nat} {x : RArgs V cap pre} {t s1 : MachineData} {g : LS} {r cv : Nat}
    {w0 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64}
    (hF : FRegs V cap pre dc x t s1) (hLI : LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g)
    (hR12 : R12 V cap pre x g s1) (hpl : g.pl = .absent)
    (hlr : g.wi.lr = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11])
    (hw2 : ∀ j, 2 ≤ j → j < 12 → wd g.wi.lr j = 0#64) (hw0 : w0.toNat = keyCode r)
    (hr26 : r < 27) (hLM : LMem x.L g.kvs (keySpell r) cv) (hcv : g.c < cv) (hAt : At x.L cv)
    (hdi : s1.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv)
    (hbx : s1.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cv)
    (hbp : s1.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)) :
    PayPre V cap pre dc x t ⟨g.c, g.kvs, g.idx, g.pl,
      { g.wi with lr := [w0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] }, g.s16, g.s24⟩ r cv s1 := by
  obtain ⟨hok, hacc, hdec, hidx, hgc, hgnl⟩ := hLI
  refine ⟨hF, ⟨pok_lr_r2 hok rfl, pacc_lr_r2 hacc, hdec, ?_, hgc, hgnl⟩, hR12, hpl, hw0, ?_, hr26, hLM, hcv, hAt,
    hdi, hbx, hbp⟩
  · refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
    · have := hidx.1 h1 h2
      rw [hlr] at this
      exact this
    · have := hidx.2 h1
      rw [hlr] at this
      exact this
  · intro j hj2 hj12
    have := hw2 j hj2 hj12
    rw [hlr] at this
    rcases j with _ | _ | j
    · omega
    · omega
    · exact this

omit [XHost] in
/-- `pg_meta`'s result at the value `cv`: the object read up to `cv + n`, `n > 0`, no LF before. -/
theorem meta_step_r2 {L : List (BitVec 8)} {cv n : Nat} {kvs : List (String × Json)}
    (hcvL : cv ≤ L.length) (hcv : 0x0A#8 ∉ L.take cv) (hn : n ≤ (L.drop cv).length)
    (hnl : 0x0A#8 ∉ (L.drop cv).take n)
    (hpv : parseValue (line (L.drop cv)) = some (.obj kvs, (line (L.drop cv)).drop n)) :
    0 < n ∧ cv + n ≤ L.length ∧ 0x0A#8 ∉ L.take (cv + n) ∧
      parseValue (line (L.drop cv)) = some (.obj kvs, line (L.drop (cv + n))) := by
  have e : (line (L.drop cv)).drop n = line (L.drop (cv + n)) := by
    rw [line_drop_eq_pj hn hnl, List.drop_drop]
    try rw [Nat.add_comm]
  refine ⟨?_, by rw [List.length_drop] at hn; omega, nolf_add_pj hcv hnl, by rw [← e]; exact hpv⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have := parseValue_shorter_pj hpv
    simp at this
  · exact h0

omit [XHost] in
/-- `pg_ind`'s result at the value `cv` (after `At`'s whitespace skip): the value read up to `cv + q`. -/
theorem ind_step_r2 {L : List (BitVec 8)} {cv q : Nat} {v : Json}
    (hAt : At L cv) (hq : q ≤ (L.drop cv).length) (hnl : 0x0A#8 ∉ (L.drop cv).take q)
    (hpv : parseValue (skipWs (line (L.drop cv))) = some (v, (line (L.drop cv)).drop q)) :
    0 < q ∧ cv + q ≤ L.length ∧ 0x0A#8 ∉ L.take (cv + q) ∧
      parseValue (line (L.drop cv)) = some (v, line (L.drop (cv + q))) := by
  have e : (line (L.drop cv)).drop q = line (L.drop (cv + q)) := by
    rw [line_drop_eq_pj hq hnl, List.drop_drop]
    try rw [Nat.add_comm]
  rw [hAt.2.2] at hpv
  have hcvL := hAt.1
  refine ⟨?_, by rw [List.length_drop] at hq; omega, nolf_add_pj hAt.2.1 hnl, by rw [← e]; exact hpv⟩
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0
    have := parseValue_shorter_pj hpv
    simp at this
  · exact h0

omit [XHost] in
/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1_r2 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- `sat_open1_r2` under a WP judgement. -/
theorem wpS_open1_r2 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1_r2 hm; h a hφ m hm'

/-- The reader's access facts after `pg_ind` (bases and capacities kept). -/
theorem objAcc_keep_r2 {S : BitVec 64} {c c' : Obj.Cells} {X Y : Nat → Prop} (h : Obj.ObjAcc S c)
    (hk : (PgInd.reset c).Keep c' X Y) : Obj.ObjAcc S c' := by
  obtain ⟨-, ⟨hLb, hLW, -⟩, ⟨hIb, hIW, -⟩, ⟨hRb, hRW, -⟩, -⟩ := hk
  obtain ⟨h1, h2, ⟨hL1, hL2⟩, ⟨hI1, hI2⟩, ⟨hR1, hR2⟩, h6⟩ := h
  refine ⟨h1, h2, ⟨?_, hL2⟩, ⟨?_, hI2⟩, ⟨?_, hR2⟩, h6⟩
  · rw [hLb, hLW]; exact hL1
  · rw [hIb, hIW]; exact hI1
  · rw [hRb, hRW]; exact hR1

omit [XHost] in
/-- `cmpl $c, %eax; je` taken: the key's action is `c`. -/
theorem act_eq_r2 {w : BitVec 64} {n c : Nat} (hw : w = BitVec.ofNat 64 n) (hn : n < 2 ^ 32)
    (h : BitVec.setWidth 32 w = BitVec.ofNat 32 c) (hc : c < 2 ^ 32) : n = c := by
  subst hw
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
/-- `cmpl $c, %eax; je` not taken: the key's action is not `c`. -/
theorem act_ne_r2 {w : BitVec 64} {n c : Nat} (hw : w = BitVec.ofNat 64 n) (_hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 w == BitVec.ofNat 32 c) = false) : n ≠ c := by
  intro e
  subst e
  rw [beq_eq_false_iff_ne] at h
  apply h
  subst hw
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- LREC word 0 empty: the payload is absent and its words 2-11 are 0. -/
theorem pl0_r2 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {pl : LinePayload}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64}
    (h : PlAt base L wi lr pl) (hlr : lr = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11]) (h0 : l0 = 0#64) :
    pl = .absent ∧ ∀ j, 2 ≤ j → j < 12 → wd lr j = 0#64 := by
  have hc := plAt_code_pj h
  rw [hlr, h0] at hc
  have hpl : pl = .absent := pl_absent_r2 (by rw [← hc]; rfl)
  subst hpl
  exact ⟨rfl, h.2⟩

/-- The measure falls from `payload` to a value region at the same cursor. -/
theorem pm_pay_r2 {x : RArgs V cap pre} {cv : Nat} : pm V cap pre x cv 56 < pm V cap pre x cv 58 := by
  unfold pm
  exact Nat.add_lt_add_left (by decide) _

/-! ## The region `strv` -/

theorem r_strv' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.strv g r cv) := by
  xenter hk
  obtain ⟨⟨hF, hLI, hR12, hpl, hw0, hw2, hr26, hLM, hcv, hAt, hdi, hbx, hbp⟩, ha6⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, hDA, hLAcc⟩, hdec, hidx, hgc, hgnl⟩ := hLI0
  have hcvL : cv < x.L.length := hAt.1
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  have hstrL := strL_r2 hstr
  refine wpS_rd_r2 (a := x.base) (L := x.L) cv .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [FMem]; xent) (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub cv 1 (by omega)
  xrun hk
  · xend
    simp only [FMem] at hm
    exact give_r2' h14 h15 hdf hkept (by have h1 := give_mem_r2 hm; xdrop_r2 h1)
  rename_i hq
  have hq' : x.L[cv]? = some 0x22#8 := byte_eq_r2 hcvL hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv + 1) := nolf_succ_pj hAt.2.1 hq' (by decide)
  simp only [FMem, PCells, qw, wcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lrecS_r2 _ _ hlr12, ← h14, ← h15, lend_split_r2 x.base x.L (j := cv + 1) (by omega)]
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 (cv + 1), x.L.drop (cv + 1), s.regs.r14.toBitVec + 1296#64,
    wd g.wi.lr 2, wd g.wi.lr 3, s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := fr1)
  case hd => omega
  case hmem =>
    simp only [strLC_r2, lendC, strOwn_r2, strQ_r2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩, hL64⟩
      hnl1, hLOK.sbuf, hLOK.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_one_r2]
  case hacc =>
    have hW := hLAcc.1
    rw [← h14] at hW
    refine ⟨?_, hLAcc.2.2.2.2.2.2, ?_, ?_, hLAcc.2.2.1, ?_⟩
    · rw [List.length_drop]; exact hrL.sub (cv + 1) (x.L.length - (cv + 1)) (by omega)
    · exact RdOK.of_wr (hW.sub 1616 8 (by omega))
    · exact hW.sub 1296 16 (by omega)
    · exact RdOK.of_wr (hW.sub 2176 8 (by omega))
  case hstk => exact stk_call_r2 hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    repeat (replace hm' := any_absorb_r2 hm')
    simp only [strLC_r2, lendC, PsStrC16.psStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (gend_r2' h14 h15 hkept hg hm'))
  case hret =>
    intro s' hres
    simp only [strLC_r2, lendC, strQ'_r2]
    refine wpS_open2o_r2 (fun ptr buf' hsr => ?_)
    obtain ⟨n, str, hdx, hax, hn0, hnL, hnl2, hps, hpv, hsat⟩ :=
      str_step_r2 (wi := strImg_r2 g.wi ptr s'.regs.rax.toBitVec buf') rfl rfl hcvL hq' hAt.2.1 hsr rfl rfl
    have hax2 : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := hax
    have hdx2 : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (cv + 1) + BitVec.ofNat 64 n := hdx
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hLOK.sbuf
      · exact hb
    have hsz := strAt_size_r2 hsat hL64 hsb' hLOK.cap28
    have hcL : cv + 1 + n < x.L.length := lt_of_nolf_r2 hLA hnl2
    have h16 : keyCode r = 16 := (line_strval_pk hr26 ha6 str g.idx).2
    xrun hk
    xcut (.rdx ⟨cv + 1 + n, g.kvs ++ [(keySpell r, .str str)], g.idx, .expr (.strVal str),
      strImg_r2 g.wi ptr s'.regs.rax.toBitVec buf', g.s16, g.s24⟩)
    · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, ?_, ?_⟩
      · refine linv_mk_r2 _ _ _ _ _ _ hLI rfl ⟨hLOK.lit, rfl, hLOK.areas, hsb', hLOK.cap28, hLOK.xle, hLOK.ord, hLOK.lw32, hLOK.nn0, hLOK.ib0, hLOK.bb64, hLOK.db64,
            hLOK.dcap32⟩
          hLAcc ?_ ?_ hcL hnl2
        · rw [dlm_append_pj, hdec, hpl]
          exact (line_strval_pk hr26 ha6 str g.idx).1
        · exact ⟨fun h1 _ => hidx.1 h1 (by rw [hpl]; decide), fun h1 => hidx.2 h1⟩
      · refine ⟨?_, ?_, hsat⟩
        · show (wd g.wi.lr 0).toNat = 16
          rw [← h16]; exact hw0
        · show (s'.regs.rax.toBitVec).toNat = _
          rw [hax2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
      · exact hLM (.str str) (cv + 1 + n) (by omega) (by omega) hnl2 hpv
      · show s'.regs.rdx.toBitVec = _
        rw [hdx2, addr_add_r2]
    · simp only [FMem, PCells, qw, wcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, strImg_r2, set23_r2,
        pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, LImg.xcap]
      simp only [strOwn_r2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, Reg64s.get64, afterCall, LImg.xcap] at hm
      rw [lend_split_r2 x.base x.L (j := cv + 1) (by omega), ← h14, ← h15]
      xsep hm
    · exact pm_lt_r2 (by omega) (by omega) (by decide)

/-! ## The region `payload` -/

theorem r_payload' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hmeta : PgMeta.metaC.Meets dc (Kraken.Labels.label! "pg_meta"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.payload g r cv) := by
  xenter hk
  obtain ⟨⟨hF, hLI, hPl, hR12⟩, hr26, ha1, hLM, hcv, hAt, hax, hcx, hbx, hbp⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, hDA, hLAcc⟩, hdec, hidx, hgc, hgnl⟩ := hLI0
  have hcvL : cv < x.L.length := hAt.1
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlok : LOKc cap x.p g.wi := hLOK
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact hLAcc.1.sub 1280 96 (by omega)
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_r2 hlr12
  have hka := keyAct_lt_r2 r
  have hw0 : (s.regs.rcx.toBitVec).toNat = keyCode r := by
    rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := keyCode_lt_r2 r; omega)]
  simp only [FMem, pcells_r2, LCellsC_def, LCells_def]
  rw [lend_split_r2 x.base x.L (j := cv) (by omega), hlr, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  xrun hk
  rw [lrec_cells_r2 s.regs.r14.toBitVec]
  generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
  xrun hk
  · xend
    exact give_r2' h14 h15 hdf hkept (by have h1 := give_mem_r2 hm; xdrop_r2 h1)
  · rename_i h0 hc4
    have hk4 := act_eq_r2 hax hka hc4 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.obj ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk4⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2
    have hk2 := act_eq_r2 hax hka hc2 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.nat ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk2⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3
    have hk3 := act_eq_r2 hax hka hc3 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.pair ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk3⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5
    have hk5 := act_eq_r2 hax hka hc5 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.qnat ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk5⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6
    have hk6 := act_eq_r2 hax hka hc6 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.strv ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk6⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6 hc7
    have hk7 := act_eq_r2 hax hka hc7 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.ind ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk7⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6 hc7 hc9
    have hk9 := act_eq_r2 hax hka hc9 (by decide)
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    xcut (.bytev ⟨g.c, g.kvs, g.idx, g.pl, { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11] }, g.s16, g.s24⟩ r cv)
    · exact ⟨paypre_mk_r2 ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ hLI hR12 hpl0 hlr hw2 hw0 hr26 hLM
        hcv hAt hbx hbx hbp, hk9⟩
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, xcap_lr_r2]
      xnormt
      rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
      xsep hm
    · exact pm_pay_r2
  · rename_i h0 hc4 hc2 hc3 hc5 hc6 hc7 hc9
    have hk8 : keyAct r = 8 := by
      have h18 := keyAct_pk hr26
      have n4 := act_ne_r2 hax hka hc4
      have n2 := act_ne_r2 hax hka hc2
      have n3 := act_ne_r2 hax hka hc3
      have n5 := act_ne_r2 hax hka hc5
      have n6 := act_ne_r2 hax hka hc6
      have n7 := act_ne_r2 hax hka hc7
      have n9 := act_ne_r2 hax hka hc9
      omega
    obtain ⟨hpl0, hw2⟩ := pl0_r2 hPl hlr h0
    have h23 : keyCode r = 23 := (act8_l_pk r (List.mem_range.mpr hr26) hk8).1
    have hrd : RdOK s.regs.rbx.toBitVec 1 := by rw [hbx]; exact hrL.sub cv 1 (by omega)
    refine wpS_rd_r2 (a := x.base + BitVec.ofNat 64 cv) (L := x.L.drop cv) 0 .W8 (addr := s.regs.rbx.toBitVec)
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hbx]; simp) (fun r0 => ?_)
    xrun hk
    · xend
      exact give_r2' h14 h15 hdf hkept (by have h1 := give_mem_r2 hm; xdrop_r2 h1)
    xcallHe hmeta with (⟨x.base + BitVec.ofNat 64 cv, x.L.drop cv, s.regs.r14.toBitVec, g.wi.xB, g.wi.xlim⟩ :
      PgMeta.MArgs) (frame := fr1)
    case hd => omega
    case hmem =>
      simp only [PgMeta.metaC, PgMeta.XCells, PgMeta.MArgs.cap, LImg.xcap, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      exact ⟨hbx, rfl, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩, hL64⟩
        hAt.2.1, hlok.xle⟩
    case hacc =>
      have hW := hLAcc.1
      rw [← h14] at hW
      refine ⟨?_, RdOK.of_wr (hW.sub 680 16 (by omega)), RdOK.of_wr hLAcc.2.2.2.1, hLAcc.2.2.2.1⟩
      rw [List.length_drop]; exact hrL.sub cv (x.L.length - cv) (by omega)
    case hstk => exact stk_call_r2 hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      repeat (replace hm' := any_absorb_r2 hm')
      simp only [PgMeta.metaC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
      have hg : GiveUpAt s a' s' := by
        obtain ⟨g1, g2, g3, g4, g5⟩ := hends
        exact ⟨g1, g2, g3, g4, g5⟩
      exact Runs.done (Or.inl (gend_r2' h14 h15 hkept hg hm'))
    case hret =>
      intro s' hres
      obtain ⟨n, kvs', hdx, hnL, hnl, hpv⟩ := hres
      obtain ⟨hn0, hcn, hnl2, hpv2⟩ := meta_step_r2 (Nat.le_of_lt hcvL) hAt.2.1 hnL hnl hpv
      have hdx2 : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 cv + BitVec.ofNat 64 n := hdx
      simp only [PgMeta.metaC]
      xrun hk
      xcut (.rdx ⟨cv + n, g.kvs ++ [(keySpell r, .obj kvs')], g.idx, .header,
        { g.wi with lr := [s.regs.rcx.toBitVec, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] }, g.s16, g.s24⟩)
      · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, ?_, ?_⟩
        · refine linv_mk_r2 _ _ _ _ _ _ hLI rfl
            ⟨hlok.lit, rfl, hlok.areas, hlok.sbuf, hlok.cap28, hlok.xle, hlok.ord, hlok.lw32, hlok.nn0, hlok.ib0, hlok.bb64, hlok.db64, hlok.dcap32⟩
            hLAcc ?_ ⟨fun h1 _ => ?_, fun h1 => ?_⟩ (lt_of_nolf_r2 hLA hnl2) hnl2
          · rw [dlm_append_pj, hdec, hpl0]
            exact (line_meta_pk hr26 hk8 kvs' g.idx).1
          · have := hidx.1 h1 (by rw [hpl0]; decide)
            rw [hlr] at this
            exact this
          · have := hidx.2 h1
            rw [hlr] at this
            exact this
        · show (s.regs.rcx.toBitVec).toNat = 23
          rw [hw0, h23]
        · exact hLM (.obj kvs') (cv + n) (by omega) hcn hnl2 hpv2
        · show s'.regs.rdx.toBitVec = _
          rw [hdx2, addr_add_r2]
      · simp only [PgMeta.XCells, PgMeta.MArgs.cap] at hm
        simp only [FMem, pcells_r2, LCellsC_def, LCells_def, pointsToWords64_cons, pointsToWords64_nil, LImg.xcap]
        xnormt
        rw [← h14, lrec_cells_r2, hlq, lend_split_r2 x.base x.L (j := cv) (by omega)]
        xsep hm
      · exact pm_lt_r2 (by omega) (by omega) (by decide)

/-! ## The region `ind` -/

def IndRes2_r2 (x : PgInd.IArgs) (rdx : BitVec 64) (c' : Obj.Cells) : Prop :=
  ∃ q v d, rdx = x.p + BitVec.ofNat 64 q ∧ q ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take q ∧
    parseValue (skipWs (line x.L)) = some (v, (line x.L).drop q) ∧ decodeInductive v = .ok d ∧
    Obj.IndLRec (PgInd.lrecOf c'.IA.W) c' d ∧ (PgInd.reset x.c).Keep c' (Obj.Span 0 10) (fun _ => False) ∧
    c'.OK ∧ Obj.IndApartAt (PgInd.lrecOf c'.IA.W) c' d

/-- `pg_ind`'s contract with `IndRes2_r2`. -/
def indC2_r2 : Contract PgInd.IArgs where
  pre := PgInd.pgIndC.pre
  args := PgInd.pgIndC.args
  post x _ s := ∃∗ c' : Obj.Cells, ⌜IndRes2_r2 x s.regs.rdx.toBitVec c'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ Obj.ObjCells x.S c' ∗ PgInd.BaseCells x.S x.c ∗
      ((x.S + 1280#64) ↦₆₄* PgInd.lrecOf c'.IA.W))
  ends := PgInd.pgIndC.ends
  acc := PgInd.pgIndC.acc

theorem r_ind_core_r2' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hind : indC2_r2.Meets dc (Kraken.Labels.label! "pg_ind"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.ind g r cv) := by
  xenter hk
  obtain ⟨⟨hF, hLI, hR12, hpl, hw0, hw2, hr26, hLM, hcv, hAt, hdi, hbx, hbp⟩, ha7⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, hDA, hLAcc⟩, hdec, hidx, hgc, hgnl⟩ := hLI0
  have hcvL : cv < x.L.length := hAt.1
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  have hlok : LOKc cap x.p g.wi := hLOK
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlr⟩ := len12_r2 hlr12
  simp only [FMem, pcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lend_split_r2 x.base x.L (j := cv) (by omega), hlr, ← h14, ← h15]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  xrun hk
  xcallHe hind with (⟨x.base + BitVec.ofNat 64 cv, x.L.drop cv, s.regs.r14.toBitVec, g.wi.c,
    [l0, l1, l2, l3, l4, l5, l6, l7]⟩ : PgInd.IArgs) (frame := fr1)
  case hd => omega
  case hmem =>
    simp only [indC2_r2, PgInd.pgIndC, PgInd.BaseCells_def, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdi, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩, hL64⟩
      hAt.2.1, rfl, hlok.areas.1.2, hlok.areas.2.1.2, hlok.areas.2.2.2, rfl⟩
  case hacc =>
    have hW := hLAcc.1
    rw [← h14] at hW
    have hOA := hLAcc.2.1
    rw [← h14] at hOA
    refine ⟨?_, hOA, RdOK.of_wr (hW.sub 752 8 (by omega)), RdOK.of_wr (hW.sub 776 8 (by omega)),
      RdOK.of_wr (hW.sub 800 8 (by omega)), hW.sub 1280 64 (by omega)⟩
    rw [List.length_drop]; exact hrL.sub cv (x.L.length - cv) (by omega)
  case hstk => exact stk_call_r2 hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    repeat (replace hm' := any_absorb_r2 hm')
    simp only [indC2_r2, PgInd.pgIndC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (gend_r2' h14 h15 hkept hg hm'))
  case hret =>
    intro s' hres
    simp only [indC2_r2]
    refine wpS_open1_r2 (fun c' hir => ?_)
    obtain ⟨q, v, d, hdx, hqL, hnlq, hpv, hdv, hlrec, hkeep, hcok, hapart⟩ := hir
    obtain ⟨hq0, hqL', hnl2, hpv2⟩ := ind_step_r2 hAt hqL hnlq hpv
    obtain ⟨hdecl, h22⟩ := line_ind_pk hr26 ha7 hdv g.idx
    have hlrec0 := hlrec
    rw [Obj.IndLRec_def] at hlrec0
    obtain ⟨ts, cs, rs, hdeq, -⟩ := hlrec0
    subst hdeq
    have hdx2 : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 cv + BitVec.ofNat 64 q := hdx
    have hLAb : c'.LA.b = g.wi.c.LA.b := hkeep.2.1.1
    have hIAb : c'.IA.b = g.wi.c.IA.b := hkeep.2.2.1.1
    have hRAb : c'.RA.b = g.wi.c.RA.b := hkeep.2.2.2.1.1
    have hLAW : c'.LA.W.length = g.wi.c.LA.W.length := hkeep.2.1.2.1
    have hcL : cv + q < x.L.length := lt_of_nolf_r2 hLA hnl2
    have htk : ((PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11]).set 1 0#64).take 8 = PgInd.lrecOf c'.IA.W := rfl
    have hfu := Obj.Cells.Keep.fuel_le hkeep
    xrun hk
    xcut (.rdx ⟨cv + q, g.kvs ++ [(keySpell r, v)], g.idx, .decl (.ind ts cs rs),
      { g.wi with c := c', lr := PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11] }, g.s16, g.s24⟩)
    · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, ?_, ?_⟩
      · refine linv_mk_r2 _ _ _ _ _ _ hLI rfl
          ⟨hlok.lit, rfl, hcok, hlok.sbuf, hlok.cap28, hlok.xle, hlok.ord, by rw [hLAW]; exact hlok.lw32, hlok.nn0,
            by rw [hIAb]; exact hlok.ib0, hlok.bb64, hlok.db64, hlok.dcap32⟩
          ⟨hLAcc.1, objAcc_keep_r2 hLAcc.2.1 hkeep, hLAcc.2.2.1, hLAcc.2.2.2.1, hLAcc.2.2.2.2.1,
            hLAcc.2.2.2.2.2.1, hLAcc.2.2.2.2.2.2⟩ ?_ ?_ hcL hnl2
          (hk := ⟨⟨hkeep.1, rfl, hfu⟩, rfl, rfl, rfl, rfl⟩)
        · rw [dlm_append_pj, hdec, hpl]
          exact hdecl
        · exact ⟨fun _ h => (h rfl).elim, fun _ => rfl⟩
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · show Obj.IndLRec (((PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11]).set 1 0#64).take 8) c' _
          rw [htk]; exact hlrec
        · show Obj.IndApartAt (((PgInd.lrecOf c'.IA.W ++ [l8, l9, l10, l11]).set 1 0#64).take 8) c' _
          rw [htk]; exact hapart
      · exact hLM v (cv + q) (by omega) hqL' hnl2 hpv2
      · show s'.regs.rdx.toBitVec = _
        rw [hdx2, addr_add_r2]
    · simp only [FMem, pcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, PgInd.lrecOf, List.cons_append,
        List.nil_append, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, LImg.xcap]
      simp only [PgInd.BaseCells_def, PgInd.lrecOf, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
        BitVec.add_assoc, BitVec.reduceAdd, LImg.xcap] at hm
      rw [hLAb, hIAb, hRAb, lend_split_r2 x.base x.L (j := cv) (by omega), ← h14, ← h15]
      xsep hm
    · exact pm_lt_r2 (by omega) (by omega) (by decide)

theorem ind_apart_r2 {dc : Nat} (hind : PgInd.pgIndC.Meets dc (Kraken.Labels.label! "pg_ind")) :
    indC2_r2.Meets dc (Kraken.Labels.label! "pg_ind") :=
  hind

/-- Region `ind`: `pg_ind` at the value (an inductive's payload into the areas and LREC), to `rdx`. -/
theorem r_ind' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hind : PgInd.pgIndC.Meets dc (Kraken.Labels.label! "pg_ind"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.ind g r cv) :=
  r_ind_core_r2' hk room dc (ind_apart_r2 hind) x R ra t g r cv

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
