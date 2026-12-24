import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.PgObj
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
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

theorem wcells_r7 (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

omit [XHost] in
theorem stk_addr_r7 {dc : Nat} (r : BitVec 64) (hdc : dc + 88 < 2 ^ 64) :
    r + 72#64 - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 dc = r - 8#64 := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem stk_acc_r7 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : RdOK (r - 8#64) 88 ∧ WrOK (r - 8#64) 88 := by
  subst hsp
  obtain ⟨h1, h2⟩ := hstk
  have a1 := h1.sub dc 88 (by lia)
  have a2 := h2.sub dc 88 (by lia)
  rw [stk_addr_r7 r hdc] at a1 a2
  exact ⟨a1, a2⟩

theorem wpS_doff_r7 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {kk j : Nat} (hM : M ⊢ PgTables.TabImg ∗ F) (hk : IsObjKind kk)
    (hj : j < nrows kk) {addr : BitVec 64}
    (haddr : addr = PgTables.descAddr + BitVec.ofNat 64 (kdesc kk + 32 * j + 40))
    (h : MemRd (Satisfies M) addr .W32 (BitVec.ofNat 32 (drowOff kk j)) → wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := by
  apply h; rw [haddr]; exact ((desc_rd_pk hM hk).2.2 j hj).2.2

/-- A 64-bit store into LREC's word `w`, in a WP goal. -/
theorem wpS_lrec_wr_r7 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {S : BitVec 64} {lr : List (BitVec 64)} {w : Nat}
    (hM : M ⊢ ((S + 1280#64) ↦₆₄* lr) ∗ F) (hw : w < lr.length) (hw64 : 8 * w < 2 ^ 64) {addr : BitVec 64}
    (haddr : addr = S + 1280#64 + BitVec.ofNat 64 (8 * w)) (val : BitVec 64)
    (h : MemWr (Satisfies M) addr .W64 val (Satisfies (((S + 1280#64) ↦₆₄* lr.set w val) ∗ F)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := by
  apply h
  have h1 := ConLecheX86.Prove.Store.MemWr.of_words64_in (ea := addr) (off := 8 * w) (v := val) hM
    (by rw [haddr, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia) (by lia) (by lia)
  rwa [show 8 * w / 8 = w by lia] at h1

/-- `movq %rax, (%rsi,%rcx)` by a store fact at its address (the word list's index is symbolic). -/
theorem wpS_stidx_r7 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M M' : DataMem → Prop} {ea : BitVec 64}
    (hea : s.regs.get64 .rsi + s.regs.get64 .rcx * BitVec.ofNat 64 Width.W8.bytes + (0 : Int64).toBitVec = ea)
    (hM : MemWr M ea .W64 (s.regs.get64 .rax) M') (hw : WrOK ea 8)
    (h : wpS rest Q E s M') :
    wpS (.instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W8⟩, .int64 0⟩)
        (.regOrMem (.reg (.low .rax .W64))))) :: rest) Q E s M := by
  subst hea
  exact wpS_mov (OpRdM.rm RdM.reg64) (WrM.mem AddrEq.base_idx_disp hM hw) h

omit [XHost] in
theorem wd_set_ne_r7 (l : List (BitVec 64)) {i w : Nat} (v : BitVec 64) (h : i ≠ w) :
    wd (l.set w v) i = wd l i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

omit [XHost] in
/-- No LF among the first `e` bytes of a line: `e` is before its end. -/
theorem lt_of_nolf_r7 {L : List (BitVec 8)} {e : Nat} (hL : LineAt L) (he : e ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take e) : e < L.length := by
  rcases Nat.lt_or_ge e L.length with h | h
  · exact h
  · exfalso
    obtain ⟨⟨eL, heL, -⟩, -⟩ := hL
    apply hnl
    rw [List.take_of_length_le h]
    exact List.mem_of_getElem? heL

/-! ### Calls from a cut: the callees' stack, the line's lend, a byte of the line -/

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`): its grant `dc` and the
return cell lie in the entry's grant of `dc + 80`. -/
theorem stk_call_r7 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr) :
    StackAt dc (r - 8#64) := by
  subst hsp
  have e : r - 8#64 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
/-- The lend of the line, split at an offset. -/
theorem lend_split_r7 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

omit [XHost] in
theorem addr_add_r7 (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- The lend of the line from `i` on, split again at `j`. -/
theorem lend_drop_split_r7 (a : BitVec 64) (L : List (BitVec 8)) {i j : Nat} (hij : i ≤ j) (hj : j ≤ L.length) :
    ((a + BitVec.ofNat 64 i) ↦ᵣ L.drop i) =
      ((a + BitVec.ofNat 64 i) ↦ᵣ (L.drop i).take (j - i)) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  rw [lend_split_r7 (a + BitVec.ofNat 64 i) (L.drop i) (j := j - i) (by simp only [List.length_drop]; lia),
    List.drop_drop, addr_add_r7, show i + (j - i) = j by lia]

omit [XHost] in
theorem lineInv_drop_r7 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
    LineInv (L.drop i) := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi : i ≤ eL := by
    rcases Nat.lt_or_ge eL i with h | h
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨eL, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h' => absurd h h'), heL]⟩
    · exact h
  refine ⟨⟨eL - i, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show i + (eL - i) = eL by lia, heL]
  · rw [List.length_drop]; lia
  · rw [List.length_drop]; lia

theorem rd_drop_r7 {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by lia)

/-- A load from read-only bytes inside the memory assertion of a WP goal. -/
theorem wpS_rd_r7 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

omit [XHost] in
theorem wob8_r7 (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

omit [XHost] in
theorem byte_drop_r7 {L : List (BitVec 8)} {e kk : Nat} (h : e + kk < L.length) :
    wordOfBytes Width.W8 (List.take 1 (List.drop kk (List.drop e L))) = L[e + kk] := by
  rw [take1_of_lt (by simp only [List.length_drop]; lia)]
  rw [wob8_r7]
  simp only [List.getElem_drop]

/-! ### `ps_str` with STRBUF's base word lent read-only, give-ups, LREC as cells -/

omit [XHost] in
theorem any_absorb_r7 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r7 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r7 " ident : tactic
macro_rules
  | `(tactic| xdrop_r7 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r7 $h; xdrop_r7 h'))

omit [XHost] in
theorem lends_ro_r7 (a : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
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
theorem lends_roAll_r7 (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ᵣ bs) (a ↦ᵣ bs) := by
  induction bs generalizing a with
  | nil => exact Lends.emp
  | cons b bs ih =>
    have h1 := lends_ro_r7 a [b] (by simp)
    have e1 : (a ↦ᵣ [b]) = pointsTo8RO a b := by
      show pointsTo8RO a b ∗ emp = _
      rw [sepConj_emp]
    rw [e1] at h1
    exact Lends.sepConj h1 (ih (a + 1#64))

def strOwn_r7 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  ((x.S + 1616#64) ↦₆₄ x.base) ∗ ((x.S + 2176#64) ↦₆₄ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
    (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)

def strQ_r7 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  (x.sl ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)

def strQ'_r7 (x : PsStrC16.StrArgs) (_ s : MachineData) : SepProp :=
  ∃∗ ptr : BitVec 64, ∃∗ buf' : List (BitVec 8),
    ⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))

def strLC_r7 : Contract PsStrC16.StrArgs := lendC PsStrC16.psStrC strOwn_r7 strQ_r7 strQ'_r7

theorem strL_r7 {dc : Nat} (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) :
    strLC_r7.Meets dc (Kraken.Labels.label! "ps_str") := by
  refine meets_lend hstr strOwn_r7
    (fun x _ => ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗ ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes))
    strQ_r7 strQ'_r7 ?_ ?_ ?_ ?_
  · intro x _
    exact Lends.sepConj (Lends.pointsTo64 _ _)
      (Lends.sepConj (Lends.pointsTo64 _ _) (Lends.sepConj (lends_roAll_r7 _ _) (lends_roAll_r7 _ _)))
  · intro x t
    simp only [PsStrC16.psStrC, strQ_r7]
    xent
  · intro x t s
    simp only [PsStrC16.psStrC, strQ'_r7]
    refine Lend.post_sepExists fun ptr => Lend.post_sepExists fun buf' => ?_
    exact Entails.trans (Entails.of_eq (Q := (⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))) ∗ ((x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap))) (by ac_rfl))
      (sepConj_mono_right (entails_anyHeap _))
  · intro x t s
    simp only [strQ'_r7]
    exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _)
        (SepProp.NoRO.pointsToBytes _ _))

/-- A call's post with the lend's part `O` in front of two ghost values: opened. -/
theorem wpS_open2o_r7 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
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

omit [XHost] in
theorem lrec12_r7 (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) :
    (a ↦₆₄* lr) = ((a ↦₆₄ wd lr 0) ∗ ((a + 8#64) ↦₆₄ wd lr 1) ∗ ((a + 16#64) ↦₆₄ wd lr 2) ∗
      ((a + 24#64) ↦₆₄ wd lr 3) ∗ ((a + 32#64) ↦₆₄ wd lr 4) ∗ ((a + 40#64) ↦₆₄ wd lr 5) ∗
      ((a + 48#64) ↦₆₄ wd lr 6) ∗ ((a + 56#64) ↦₆₄ wd lr 7) ∗ ((a + 64#64) ↦₆₄ wd lr 8) ∗
      ((a + 72#64) ↦₆₄ wd lr 9) ∗ ((a + 80#64) ↦₆₄ wd lr 10) ∗ ((a + 88#64) ↦₆₄ wd lr 11)) := by
  match lr, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ =>
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, List.getD_cons_zero,
      List.getD_cons_succ, BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
theorem lrecS_r7 (S : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) :
    ((S + 1280#64) ↦₆₄* lr) = (((S + 1280#64) ↦₆₄ wd lr 0) ∗ ((S + 1288#64) ↦₆₄ wd lr 1) ∗
      ((S + 1296#64) ↦₆₄ wd lr 2) ∗ ((S + 1304#64) ↦₆₄ wd lr 3) ∗ ((S + 1312#64) ↦₆₄ wd lr 4) ∗
      ((S + 1320#64) ↦₆₄ wd lr 5) ∗ ((S + 1328#64) ↦₆₄ wd lr 6) ∗ ((S + 1336#64) ↦₆₄ wd lr 7) ∗
      ((S + 1344#64) ↦₆₄ wd lr 8) ∗ ((S + 1352#64) ↦₆₄ wd lr 9) ∗ ((S + 1360#64) ↦₆₄ wd lr 10) ∗
      ((S + 1368#64) ↦₆₄ wd lr 11)) := by
  rw [lrec12_r7 _ _ h]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- LREC with words 9, 10 replaced (`def`'s safety string: its pointer and size). -/
def set910_r7 (lr : List (BitVec 64)) (a b : BitVec 64) : List (BitVec 64) :=
  [wd lr 0, wd lr 1, wd lr 2, wd lr 3, wd lr 4, wd lr 5, wd lr 6, wd lr 7, wd lr 8, a, b, wd lr 11]

omit [XHost] in
theorem set910_eq_r7 {lr : List (BitVec 64)} (h : lr.length = 12) (a b : BitVec 64) :
    (lr.set 9 a).set 10 b = set910_r7 lr a b := by
  match lr, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ => rfl

omit [XHost] in
theorem strAt_size_r7 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ptr : BitVec 64} {s : String}
    (h : StrAt base L wi ptr s) (hL : L.length < 2 ^ 64) (hsb : wi.sbuf.length = cap) (hc : cap ≤ 2 ^ 28) :
    s.utf8ByteSize < 2 ^ 64 := by
  rcases h with ⟨o, -, ho, -⟩ | ⟨-, hb⟩
  · lia
  · have h1 := congrArg List.length hb
    rw [bytes_toList_data_pj] at h1
    simp only [bytesU, List.length_map, List.length_take, hsb] at h1
    first
      | lia
      | (simp at h1; lia)

omit [XHost] in
/-- `ps_str` called at `sb` (a string's body, read once before): the same string, its UTF-8 where `StrAt` wants
it, `rax` its size. -/
theorem str_redo_r7 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {sb : Nat} {x : PsStrC16.StrArgs}
    {rax rdx ptr : BitVec 64} {buf' : List (BitVec 8)} {str : String} {rest : List UInt8}
    (hp : x.p = base + BitVec.ofNat 64 sb) (hL : x.L = L.drop sb)
    (hps : parseStringRest (line (L.drop sb)) = some (str, rest))
    (h : PsStrC16.StrRes x rax rdx ptr buf') (hb : x.base = wi.sbase) (hbuf : buf' = wi.sbuf) :
    rax = BitVec.ofNat 64 str.utf8ByteSize ∧ StrAt base L wi ptr str := by
  obtain ⟨n, s, ⟨hps', hn, -, -, hax⟩, hwh⟩ := h
  rw [hL] at hps' hn
  have e := hps'.symm.trans hps
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  refine ⟨hax, ?_⟩
  rcases hwh with ⟨hptr, -, hn', -, hby⟩ | ⟨hptr, -, hby, -⟩
  · left
    refine ⟨sb, by rw [hptr, hp], ?_, ?_⟩
    · simp only [List.length_drop] at hn; lia
    · rw [← hL]; exact hby
  · right
    exact ⟨by rw [hptr, hb], by rw [← hbuf]; exact hby⟩

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
