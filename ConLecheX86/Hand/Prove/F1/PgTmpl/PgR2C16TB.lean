import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.PgMeta
import ConLecheX86.Prove.F1.PgInd
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.SkipWs
import X86WP.Heap.LendContract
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

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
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
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
/-- No LF before `c`: `c` is before the line's LF, inside `L`. -/
theorem lt_of_nolf_r2 {L : List (BitVec 8)} {c : Nat} (hLA : LineAt L) (h : 0x0A#8 ∉ L.take c) :
    c < L.length := by
  obtain ⟨⟨e, he, hlen⟩, -⟩ := hLA
  rcases Nat.lt_or_ge e c with hc | hc
  · exfalso; apply h
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h' => absurd hc h'), he]⟩
  · lia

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
  · lia
  · have h1 := congrArg List.length hb
    rw [bytes_toList_data_pj] at h1
    simp only [bytesU, List.length_map, List.length_take, hsb] at h1
    simp at h1
    lia

omit [XHost] in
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
    refine ⟨a + 1, by rw [hptr, hp], by lia, ?_⟩
    rw [← hL]; exact hby
  · right
    exact ⟨by rw [hptr, hsb], by rw [← hbuf]; exact hby⟩

/-- LREC with words 2, 3 replaced (a string's pointer and size). -/
def set23_r2 (lr : List (BitVec 64)) (a b : BitVec 64) : List (BitVec 64) :=
  [wd lr 0, wd lr 1, a, b, wd lr 4, wd lr 5, wd lr 6, wd lr 7, wd lr 8, wd lr 9, wd lr 10, wd lr 11]

/-- The image after `ps_str` wrote LREC's words 2, 3 and STRBUF. -/
def strImg_r2 (wi : LImg) (ptr rax : BitVec 64) (buf' : List (BitVec 8)) : LImg :=
  { wi with lr := set23_r2 wi.lr ptr rax, sbuf := buf' }

/-! ## LREC as twelve words -/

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
  refine ⟨?_, by rw [List.length_drop] at hn; lia, nolf_add_pj hcv hnl, by rw [← e]; exact hpv⟩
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
  refine ⟨?_, by rw [List.length_drop] at hq; lia, nolf_add_pj hAt.2.1 hnl, by rw [← e]; exact hpv⟩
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
  lia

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
  lia

/-! ## The region `strv` -/

/-! ## The region `payload` -/

/-! ## The region `ind` -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
