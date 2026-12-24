import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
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

omit [XHost] in
theorem utf8_len_r3 (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [bytes_toList_data_pj, Array.length_toList]
  show s.toUTF8.size = _
  rw [String.toUTF8_eq_toByteArray]; rfl

theorem pcells_r3 (x : RArgs V cap pre) (B S : BitVec 64) (wi : LImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S x.q.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

omit [XHost] in
theorem wob8_r3 (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

/-- A byte of a string where `StrAt` says (in the line, or at STRBUF's base): its load and its value. -/
theorem str_byte_r3 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ptr : BitVec 64} {s : String} {i : Nat}
    {M F1 F2 : SepProp} (hs : StrAt base L wi ptr s) (hi : i < s.utf8ByteSize)
    (h1 : M ⊢ (base ↦ᵣ L) ∗ F1) (h2 : M ⊢ (wi.sbase ↦ₛ wi.sbuf) ∗ F2)
    (hrL : RdOK base L.length) (hwS : WrOK wi.sbase cap) (hsl : wi.sbuf.length = cap) :
    ∃ b : BitVec 8, X86WP.MemRd (Satisfies M) (ptr + BitVec.ofNat 64 i) .W8 b ∧
      RdOK (ptr + BitVec.ofNat 64 i) 1 ∧ s.toUTF8.toList[i]? = some (UInt8.ofBitVec b) := by
  have hlen := utf8_len_r3 s
  rcases hs with ⟨o, hp, ho, hby⟩ | ⟨hp, hby⟩
  · have hoi : o + i < L.length := by lia
    refine ⟨L[o + i], ?_, ?_, ?_⟩
    · have := ConLecheX86.Prove.F1.rd_at (o + i) .W8 h1 (by simp only [Width.bytes]; lia)
        (addr := ptr + BitVec.ofNat 64 i) (by rw [hp, BitVec.add_assoc, BitVec.ofNat_add])
      rwa [ConLecheX86.Prove.F1.take1_of_lt hoi, wob8_r3] at this
    · rw [hp, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrL.sub (o + i) 1 (by lia)
    · rw [← hby]
      simp only [bytesU, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
      rw [if_pos hi, List.getElem?_eq_getElem hoi]
      rfl
  · have hsz : s.utf8ByteSize ≤ cap := by
      have := congrArg List.length hby
      rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take, hlen, hsl] at this
      lia
    have hil : i < wi.sbuf.length := by lia
    refine ⟨wi.sbuf[i], ?_, ?_, ?_⟩
    · have := MemRd.of_bytes_at (off := i) (w := .W8) h2 (by simp only [Width.bytes]; lia)
      rwa [ConLecheX86.Prove.F1.take1_of_lt hil, wob8_r3, ← hp] at this
    · rw [hp]; exact RdOK.of_wr (hwS.sub i 1 (by lia))
    · rw [← hby]
      simp only [bytesU, List.getElem?_map, List.getElem?_take]
      rw [if_pos hi, List.getElem?_eq_getElem hil]
      rfl

omit [XHost] in
/-- A string where `StrAt` says has fewer than `2 ^ 64` bytes. -/
theorem strat_size_r3 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ptr : BitVec 64} {s : String}
    (hs : StrAt base L wi ptr s) (hL : L.length < 2 ^ 64) (hsl : wi.sbuf.length = cap) (hc : cap ≤ 2 ^ 28) :
    s.utf8ByteSize < 2 ^ 64 := by
  rcases hs with ⟨o, -, ho, -⟩ | ⟨-, hby⟩
  · lia
  · have := congrArg List.length hby
    rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take, utf8_len_r3, hsl] at this
    lia

omit [XHost] in
/-- `subl $48; cmpl $9; ja` not taken: a digit. -/
theorem dig_r3 {b : BitVec 8} (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = false) :
    (48 : UInt8) ≤ UInt8.ofBitVec b ∧ UInt8.ofBitVec b ≤ 57 := by
  have hb := b.isLt
  rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le]
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_setWidth, decide_eq_false_iff_not] at h
  simp only [UInt8.toNat_ofBitVec, UInt8.reduceToNat]
  by_cases h1 : 48 ≤ b.toNat <;> by_cases h2 : b.toNat ≤ 57 <;> simp_all <;> lia

omit [XHost] in
theorem dig_take_r3 {l : List UInt8} {i : Nat} {u : UInt8} (h : ∀ b ∈ l.take i, 48 ≤ b ∧ b ≤ 57)
    (hu : l[i]? = some u) (hd : 48 ≤ u ∧ u ≤ 57) : ∀ b ∈ l.take (i + 1), 48 ≤ b ∧ b ≤ 57 := by
  rw [List.take_add_one, hu]
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact h b hb
  · simp only [Option.toList_some, List.mem_singleton] at hb
    subst hb; exact hd

omit [XHost] in
/-- No LF before the cursor: the cursor is at or before the line's LF. -/
theorem cur_le_r3 {L : List (BitVec 8)} {e i : Nat} (he : L[e]? = some 0x0A#8) (hno : 0x0A#8 ∉ L.take i) :
    i ≤ e := by
  rcases Nat.lt_or_ge e i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h' => absurd h h'), he]⟩
  · exact h

omit [XHost] in
/-- No LF among the first `c` bytes of a line: `c` is inside the line. -/
theorem lt_of_nolf_r3 {L : List (BitVec 8)} {c : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take c) :
    c < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := hL
  have := cur_le_r3 heL hno
  lia

omit [XHost] in
theorem any_absorb_r3 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem ofNat_pred_r3 (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The lend of the line, split at an offset. -/
theorem lend_split_r3 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

/-- `xdrop_r3 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r3 " ident : tactic
macro_rules
  | `(tactic| xdrop_r3 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r3 $h; xdrop_r3 h'))

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r3 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
theorem lineInv_drop_r3 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
    LineInv (L.drop i) := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi := cur_le_r3 heL hno
  refine ⟨⟨eL - i, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show i + (eL - i) = eL by lia, heL]
  · rw [List.length_drop]; lia
  · rw [List.length_drop]; lia

theorem rd_drop_r3 {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by lia)

omit [XHost] in
theorem lrec_cells_r3 (r l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64) :
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1288#64) ↦₆₄ l1) ∗ ((r + 1296#64) ↦₆₄ l2) ∗ ((r + 1304#64) ↦₆₄ l3) ∗
      ((r + 1312#64) ↦₆₄ l4) ∗ ((r + 1320#64) ↦₆₄ l5) ∗ ((r + 1328#64) ↦₆₄ l6) ∗ ((r + 1336#64) ↦₆₄ l7) ∗
      ((r + 1344#64) ↦₆₄ l8) ∗ ((r + 1352#64) ↦₆₄ l9) ∗ ((r + 1360#64) ↦₆₄ l10) ∗ ((r + 1368#64) ↦₆₄ l11)) =
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1280#64 + 8#64) ↦₆₄ l1) ∗ ((r + 1280#64 + 16#64) ↦₆₄ l2) ∗
      ((r + 1280#64 + 24#64) ↦₆₄ l3) ∗ ((r + 1280#64 + 32#64) ↦₆₄ l4) ∗ ((r + 1280#64 + 40#64) ↦₆₄ l5) ∗
      ((r + 1280#64 + 48#64) ↦₆₄ l6) ∗ ((r + 1280#64 + 56#64) ↦₆₄ l7) ∗ ((r + 1280#64 + 64#64) ↦₆₄ l8) ∗
      ((r + 1280#64 + 72#64) ↦₆₄ l9) ∗ ((r + 1280#64 + 80#64) ↦₆₄ l10) ∗ ((r + 1280#64 + 88#64) ↦₆₄ l11)) := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
theorem plat_natpl_r3 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {c n : Nat}
    (hc : c = 3 ∨ c = 6 ∨ c = 7 ∨ c = 8) (h0 : PgLine.wn lr 0 = c) (h2 : PgLine.wn lr 2 = n) :
    PlAt base L wi lr (natPl c n) := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [natPl, PlAt] <;> exact ⟨h0, h2⟩

omit [XHost] in
theorem nat_num_r3 (v : Nat) : (Json.num (v : Int)).nat? = some v := by
  simp [Json.nat?]

omit [XHost] in
theorem xcap_lr_r3 (wi : LImg) (lr : List (BitVec 64)) : ({ wi with lr := lr } : LImg).xcap = wi.xcap := rfl

omit [XHost] in
theorem len12_r3 {l : List (BitVec 64)} (h : l.length = 12) :
    ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11, l = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] := by
  match l, h with
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11], _ => exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, rfl⟩

/-! ### `ps_str` with STRBUF's base word lent -/

omit [XHost] in
/-- Read-only bytes can be lent as themselves (their read-only image is themselves). -/
theorem lends_ro_r3 (a : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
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
theorem lends_roAll_r3 (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ᵣ bs) (a ↦ᵣ bs) := by
  induction bs generalizing a with
  | nil => exact Lends.emp
  | cons b bs ih =>
    have h1 := lends_ro_r3 a [b] (by simp)
    have e1 : (a ↦ᵣ [b]) = pointsTo8RO a b := by
      show pointsTo8RO a b ∗ emp = _
      rw [sepConj_emp]
    rw [e1] at h1
    exact Lends.sepConj h1 (ih (a + 1#64))

/-- What `ps_str`'s caller lends: STRBUF's base word (read-write in `LCells`, read-only for `ps_str`), the
bytes from the cursor and `ps_str__cls`. -/
def strOwn_r3 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  ((x.S + 1616#64) ↦₆₄ x.base) ∗ ((x.S + 2176#64) ↦₆₄ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
    (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)

/-- What `ps_str`'s caller passes besides: the slot's two words and STRBUF's bytes. -/
def strQ_r3 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  (x.sl ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)

/-- What the caller keeps of `ps_str`'s post. -/
def strQ'_r3 (x : PsStrC16.StrArgs) (_ s : MachineData) : SepProp :=
  ∃∗ ptr : BitVec 64, ∃∗ buf' : List (BitVec 8),
    ⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))

/-- The `ps_str` contract with the lend of `strOwn_r3` (`meets_lend`). -/
def strLC_r3 : Contract PsStrC16.StrArgs := lendC PsStrC16.psStrC strOwn_r3 strQ_r3 strQ'_r3

theorem strL_r3 {dc : Nat} (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) :
    strLC_r3.Meets dc (Kraken.Labels.label! "ps_str") := by
  refine meets_lend hstr strOwn_r3
    (fun x _ => ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗ ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
      (x.p ↦ᵣ x.L) ∗ (PsStr.clsAddr ↦ᵣ PsStr.clsBytes))
    strQ_r3 strQ'_r3 ?_ ?_ ?_ ?_
  · intro x _
    exact Lends.sepConj (Lends.pointsTo64 _ _) (Lends.sepConj (Lends.pointsTo64 _ _)
      (Lends.sepConj (lends_roAll_r3 _ _) (lends_roAll_r3 _ _)))
  · intro x t
    simp only [PsStrC16.psStrC, strQ_r3]
    try rw [show PsStrC16.clsAddr = PsStr.clsAddr from rfl]
    xent
  · intro x t s
    simp only [PsStrC16.psStrC, strQ'_r3]
    try rw [show PsStrC16.clsAddr = PsStr.clsAddr from rfl]
    refine Lend.post_sepExists fun ptr => Lend.post_sepExists fun buf' => ?_
    exact Entails.trans (Entails.of_eq (Q := (⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))) ∗ ((x.p ↦ᵣ x.L) ∗
      (PsStr.clsAddr ↦ᵣ PsStr.clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap))) (by ac_rfl))
      (sepConj_mono_right (entails_anyHeap _))
  · intro x t s
    simp only [strQ'_r3]
    exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _)
        (SepProp.NoRO.pointsToBytes _ _))

/-- A call's post with the lend's part `O` in front of two ghost values: opened. -/
theorem wpS_open2o_r3 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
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

/-- A load from read-only bytes inside the memory assertion of a WP goal. -/
theorem wpS_rd_r3 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (ConLecheX86.Prove.F1.rd_at o w hM hb haddr)

omit [XHost] in
/-- The byte the check compared, as the list's element. -/
theorem byte_eq_r3 {L : List (BitVec 8)} {o : Nat} {b : BitVec 8} (h : o < L.length)
    (hc : wordOfBytes .W8 (List.take 1 (List.drop o L)) = b) : L[o]? = some b := by
  rw [ConLecheX86.Prove.F1.take1_of_lt h] at hc
  have := wob8_toNat L[o]
  rw [hc] at this
  rw [List.getElem?_eq_getElem h, BitVec.eq_of_toNat_eq this.symm]

omit [XHost] in
theorem addr_add_r3 (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- A string `StrAt` places is at most the line's or STRBUF's size. -/
theorem strat_le_r3 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ptr : BitVec 64} {s : String}
    (hs : StrAt base L wi ptr s) (hsl : wi.sbuf.length = cap) (hc : cap ≤ 2 ^ 28) :
    s.utf8ByteSize ≤ L.length + 2 ^ 28 := by
  rcases hs with ⟨o, -, ho, -⟩ | ⟨-, hby⟩
  · lia
  · have := congrArg List.length hby
    rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take, utf8_len_r3, hsl] at this
    lia

theorem str_step_r3 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {a : Nat} {x : PsStrC16.StrArgs}
    {rax rdx ptr : BitVec 64} {buf' : List (BitVec 8)}
    (hp : x.p = base + BitVec.ofNat 64 (a + 1)) (hL : x.L = L.drop (a + 1)) (ha : a < L.length)
    (hq : L[a]? = some 0x22#8) (hnl : 0x0A#8 ∉ L.take a) (h : PsStrC16.StrRes x rax rdx ptr buf')
    (hsb : x.base = wi.sbase) (hbuf : buf' = wi.sbuf) :
    ∃ n s, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 s.utf8ByteSize ∧ 0 < n ∧
      a + 1 + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + 1 + n) ∧
      parseStringRest (line (L.drop (a + 1))) = some (s, line (L.drop (a + 1 + n))) ∧
      parseValue (line (L.drop a)) = some (.str s, line (L.drop (a + 1 + n))) ∧ StrAt base L wi ptr s := by
  obtain ⟨n, s, hout, hwh⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    str_out_step_pj (x := (⟨x.p, x.L, x.sl, x.w0, x.w1, x.S, x.base, x.buf⟩ : PsStr.StrArgs)) hL ha hq hnl hout
  refine ⟨n, s, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rcases hwh with ⟨hptr, -, hn, -, hby⟩ | ⟨hptr, -, hby, -⟩
  · left
    refine ⟨a + 1, by rw [hptr, hp], by lia, ?_⟩
    rw [← hL]; exact hby
  · right
    exact ⟨by rw [hptr, hsb], by rw [← hbuf]; exact hby⟩

/-- The image after `ps_str`: LREC's words `lr` and STRBUF's bytes `b`. -/
def strImg_r3 (wi : LImg) (lr : List (BitVec 64)) (b : List (BitVec 8)) : LImg := { wi with lr := lr, sbuf := b }

omit [XHost] in
theorem xcap_sb_r3 (wi : LImg) (lr : List (BitVec 64)) (b : List (BitVec 8)) :
    (strImg_r3 wi lr b).xcap = wi.xcap := rfl

omit [XHost] in
theorem give_mem_r3 {m : Mem 64} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
/-- A `ps_str` result's STRBUF has STRBUF's length. -/
theorem strres_len_r3 {x : PsStrC16.StrArgs} {rax rdx ptr : BitVec 64} {buf' : List (BitVec 8)}
    (h : PsStrC16.StrRes x rax rdx ptr buf') (hb : x.buf.length = x.cap) : buf'.length = x.cap := by
  obtain ⟨_n, _s, _ho, hwh⟩ := h
  rcases hwh with ⟨-, e, -⟩ | ⟨-, e, -⟩
  · rw [e]; exact hb
  · exact e

/-- An existential in the memory of a WP goal, opened. -/
theorem wpS_ex_r3 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ a, wpS p Q E s (Satisfies (P a))) :
    wpS p Q E s (Satisfies (∃∗ a, P a)) := by
  intro m hm
  obtain ⟨hh, ⟨a, hP⟩, hk⟩ := hm
  exact h a m ⟨hh, hP, hk⟩

omit [XHost] in
/-- An existential in a memory assertion, given its witness. -/
theorem sat_ex_r3 {α : Type} {P : α → SepProp} {m : Mem 64} (a : α) (h : m ⊨ P a) : m ⊨ ∃∗ a, P a := by
  obtain ⟨hh, hP, hk⟩ := h
  exact ⟨hh, ⟨a, hP⟩, hk⟩

omit [XHost] in
/-- The result pair's 16 bytes as two words of some values. -/
theorem mr16_r3 (r : BitVec 64) :
    memRegion r 16 = ∃∗ v : BitVec 64, ∃∗ w : BitVec 64, (r ↦₆₄ v) ∗ ((r + 8#64) ↦₆₄ w) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split r 8 8 (by decide), memRegion_eight, memRegion_eight,
    sepExists_sepConj]
  simp only [sepConj_sepExists]

omit [XHost] in
/-- LISTBUF's words after two NATs `a`, `b` were put at `top`. -/
theorem put2_r3 (lb : BitVec 64) (LW : List (BitVec 64)) (top a b : Nat) (h : top + 2 ≤ LW.length) :
    (lb ↦₆₄* NatList.put LW top [a, b]) = ((lb ↦₆₄* LW.take top) ∗
      ((lb + BitVec.ofNat 64 (8 * top)) ↦₆₄ BitVec.ofNat 64 a) ∗
      ((lb + BitVec.ofNat 64 (8 * top) + 8#64) ↦₆₄ BitVec.ofNat 64 b) ∗
      ((lb + BitVec.ofNat 64 (8 * top) + 8#64 + 8#64) ↦₆₄* LW.drop (top + 2))) := by
  show (lb ↦₆₄* (LW.take top ++ [a, b].map (BitVec.ofNat 64) ++ LW.drop (top + [a, b].length))) = _
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left (by lia),
    pointsToWords64_cons, pointsToWords64_cons]

omit [XHost] in
theorem put_length_r3 (LW : List (BitVec 64)) (top : Nat) (xs : List Nat) (h : top + xs.length ≤ LW.length) :
    (NatList.put LW top xs).length = LW.length := by
  show (LW.take top ++ xs.map (BitVec.ofNat 64) ++ LW.drop (top + xs.length)).length = _
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
  lia

omit [XHost] in
theorem natlist2_r3 (a b : Nat) : (Json.arr ([a, b].map NatList.numJ)).natList? = some [a, b] := by
  simp [Json.natList?, Json.nat?, NatList.numJ]

omit [XHost] in
/-- An array read by `pi_natlist` from the value at `a`: the step in the line. -/
theorem arr_step_r3 {L : List (BitVec 8)} {a n : Nat} {v : Json} (ha : a ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take a) (hn : n ≤ (L.drop a).length) (hlf : 0x0A#8 ∉ (L.drop a).take n)
    (hpv : parseValue (line (L.drop a)) = some (v, (line (L.drop a)).drop n)) :
    0 < n ∧ a + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + n) ∧
      parseValue (line (L.drop a)) = some (v, line (L.drop (a + n))) := by
  have hlt := parseValue_shorter_pj hpv
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hlt
    · exact h0
  simp only [List.length_drop] at hn
  refine ⟨hpos, by lia, nolf_add_pj hnl hlf, ?_⟩
  rw [hpv, line_drop_eq_pj (by simp; lia) hlf, List.drop_drop]

/-- The result pair's slot at a cut's `rsp` is writable. -/
theorem stk_slot_r3 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : WrOK r 16 := by
  subst hsp
  have e : r = r + 72#64 - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 (dc + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; exact hstk.2.sub (dc + 8) 16 (by lia)

/-- The image after `pi_natlist` and the pair's two stores: LREC's words, the fuel, LISTBUF's words. -/
def pairImg_r3 (wi : LImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) : LImg :=
  { wi with lr := lr, c := { wi.c with fuel := f, LA := { wi.c.LA with W := W' } } }

omit [XHost] in
theorem xcap_pair_r3 (wi : LImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) :
    (pairImg_r3 wi lr f W').xcap = wi.xcap := rfl

omit [XHost] in
theorem plat_pair_r3 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {c a b : Nat}
    (hc : c = 4 ∨ c = 5) (h0 : PgLine.wn lr 0 = c) (h2 : PgLine.wn lr 2 = a) (h3 : PgLine.wn lr 3 = b) :
    PlAt base L wi lr (pairPl c a b) := by
  rcases hc with rfl | rfl <;> simp only [pairPl, PlAt] <;> simp <;> exact ⟨h0, h2, h3⟩

/-! ## The regions -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
