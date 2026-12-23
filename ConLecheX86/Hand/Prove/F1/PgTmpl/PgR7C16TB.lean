import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.PgObj
import X86WP.Heap.LendContract
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

theorem wcells_r7 (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

omit [XHost] in
theorem stk_addr_r7 {dc : Nat} (r : BitVec 64) (hdc : dc + 88 < 2 ^ 64) :
    r + 72#64 - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 dc = r - 8#64 := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega

theorem stk_acc_r7 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : RdOK (r - 8#64) 88 ∧ WrOK (r - 8#64) 88 := by
  subst hsp
  obtain ⟨h1, h2⟩ := hstk
  have a1 := h1.sub dc 88 (by omega)
  have a2 := h2.sub dc 88 (by omega)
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
    (by rw [haddr, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  rwa [show 8 * w / 8 = w by omega] at h1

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

/-- `LInv` with LREC's words changed, its length and word 1 kept. -/
theorem linv_lr_r7 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (h : LInv V cap pre x B S g)
    {lr' : List (BitVec 64)} (hlen : lr'.length = g.wi.lr.length) (h1 : wd lr' 1 = wd g.wi.lr 1) :
    LInv V cap pre x B S { g with wi := { g.wi with lr := lr' } } := by
  obtain ⟨⟨hi, hv, hd, hl⟩, hacc, hdec, ⟨hidx, hidx0⟩, hc, hnl, hkp⟩ := h
  exact ⟨⟨hi, hv, hd, { hl with lr := hlen.trans hl.lr }⟩, hacc, hdec,
    ⟨fun a b => by show (wd lr' 1).toNat = _; rw [h1]; exact hidx a b,
      fun a => by show wd lr' 1 = _; rw [h1]; exact hidx0 a⟩, hc, hnl, hkp⟩

/-! ### Calls from a cut: the callees' stack, the line's lend, a byte of the line -/

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`): its grant `dc` and the
return cell lie in the entry's grant of `dc + 80`. -/
theorem stk_call_r7 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr) :
    StackAt dc (r - 8#64) := by
  subst hsp
  have e : r - 8#64 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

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
  rw [lend_split_r7 (a + BitVec.ofNat 64 i) (L.drop i) (j := j - i) (by simp only [List.length_drop]; omega),
    List.drop_drop, addr_add_r7, show i + (j - i) = j by omega]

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
  · rw [List.getElem?_drop, show i + (eL - i) = eL by omega, heL]
  · rw [List.length_drop]; omega
  · rw [List.length_drop]; omega

theorem rd_drop_r7 {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by omega)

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
  rw [take1_of_lt (by simp only [List.length_drop]; omega)]
  rw [wob8_r7]
  simp only [List.getElem_drop]

theorem pm_lt_r7 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length)
    (hr : r1 < 2 ^ 29) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  unfold pm K
  have h1 : (x.L.length + 1 - b) + 1 ≤ x.L.length + 1 - a := by omega
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem pm_le_r7 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a ≤ b) (hb : b ≤ x.L.length)
    (hr1 : r1 < 2 ^ 29) (hr : r1 < r2) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  rcases Nat.lt_or_ge a b with h | h
  · exact pm_lt_r7 h hb hr1
  · have e : a = b := by omega
    subst e; unfold pm; omega

/-! ### `ps_str` with STRBUF's base word lent read-only, give-ups, LREC as cells -/

omit [XHost] in
theorem any_absorb_r7 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r7 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r7 " ident : tactic
macro_rules
  | `(tactic| xdrop_r7 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r7 $h; xdrop_r7 h'))

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem gend_r7' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
    ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2⟩, hm⟩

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
  · omega
  · have h1 := congrArg List.length hb
    rw [bytes_toList_data_pj] at h1
    simp only [bytesU, List.length_map, List.length_take, hsb] at h1
    first
      | omega
      | (simp at h1; omega)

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
    · simp only [List.length_drop] at hn; omega
    · rw [← hL]; exact hby
  · right
    exact ⟨by rw [hptr, hb], by rw [← hbuf]; exact hby⟩

/-- `linv_mk_r2`). -/
theorem linv_mk_r7 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (c' : Nat)
    (kvs' : List (String × Json)) (pl' : LinePayload) (wi' : LImg) (s16 s24 : BitVec 64)
    (hLI : LInv V cap pre x B S g) (hd : wi'.d = g.wi.d) (hok : LOKc cap x.p wi') (hacc : LAccC cap S wi')
    (hdec : decodeLineMembers kvs' none .absent = .ok (g.idx, pl'))
    (hidx : (g.idx.isSome → plCode pl' ≠ 22 → ConLecheX86.Prove.F1.wn wi'.lr 1 = idxVal g.idx) ∧ (g.idx = none → wd wi'.lr 1 = 0#64))
    (hc : c' < x.L.length)
    (hnl : 0x0A#8 ∉ x.L.take c') (hk : LKeepC g.wi wi' := by first | exact LKeepC.refl _ | exact ⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩)
    (hsb : wi'.sbase = g.wi.sbase := by exact rfl) :
    LInv V cap pre x B S ⟨c', kvs', g.idx, pl', wi', s16, s24⟩ := by
  obtain ⟨⟨himg, hV, hD, -⟩, ⟨hSA, hVA, hIA, hDA, -⟩, -, -, -, -, hkp⟩ := hLI
  have hD' : Decl.DeclsOK (pre ++ x.p.decls) wi'.d := by rw [hd]; exact hD
  have hDA' : Decl.DeclAcc S wi'.d := by rw [hd]; exact hDA
  exact ⟨⟨himg, hV, hD', hok⟩, ⟨hSA, hVA, hIA, hDA', hacc⟩, hdec, hidx, hc, hnl,
    LKeepCB.transC hkp hk ⟨congrArg (·.db) hd, congrArg (·.bb) hd, hsb⟩⟩

/-- Region `ostore`: rax (the row value's word) into LREC at the row's offset, the row seen, to `oafter`. -/
theorem r_ostore' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS)
    (j cv' e : Nat) (v : Json) (rv : RV) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.ostore g o j cv' e v rv) := by
  xenter hk
  obtain ⟨hfr, hli, h12, hob, hj, hsj, hvk, hom, hcc, hat, hpv, hce, hel, hnl, hrv, hn64, hax, hdx, h16, h13⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hRd, hstk, hdc⟩ := hfr'
  obtain ⟨hsr, hsw⟩ := stk_acc_r7 hsp hstk hdc
  have hLAcc : LAccC cap t.regs.r14.toBitVec g.wi := hli.2.1.2.2.2.2
  have hok := hob.2.2.2.2.1
  have htab := (tab_rdok_pk hLAcc.2.2.2.2.2.1).2
  obtain ⟨hdh1, -, -, hdh4, hdh5⟩ := desc_hdr_pk hok
  have hrd4 : RdOK (g.s16 + 24#64) 4 := by
    have := htab (kdesc o.k + 32 * j + 40) (by omega)
    rw [h16, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rwa [show kdesc o.k + 16 + 32 * j + 24 = kdesc o.k + 32 * j + 40 by omega]
  have hS : WrOK (s.regs.r14.toBitVec) 4096 := by rw [h14]; exact hLAcc.1
  simp only [FMem, PCells] at hmem ⊢
  rw [show (W cap pre).ro = LRo from rfl, LRo_def] at hmem ⊢
  rw [show (W cap pre).cells t.regs.r14.toBitVec (qw V cap pre x g.wi).wi =
    (Decl.DeclCells t.regs.r14.toBitVec g.wi.d ∗ LCellsC cap t.regs.r14.toBitVec g.wi) from rfl, LCellsC_def,
    LCells_def] at hmem ⊢
  rw [← h14] at hmem ⊢
  xstep
  refine wpS_doff_r7 (kk := o.k) (j := j) (by xent) hok hj (addr := g.s16 + 24#64) ?_ (fun hrd => ?_)
  · rw [h16, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  obtain ⟨hbit, hvk1, hvk7, hoffw, hrw, -⟩ := desc_row_pk hok hj
  have hlr : g.wi.lr.length = 12 := hli.1.2.2.2.lr
  have hw12 : drowW o.k j < 12 := by
    have := hrw (drowW o.k j) (by unfold rowWords; rcases hvk with h | h | h <;> simp [h])
    omega
  refine wpS_lrec_wr_r7 (S := s.regs.r14.toBitVec) (lr := g.wi.lr) (w := drowW o.k j) (by xent) (by omega)
    (by omega) (addr := s.regs.r14.toBitVec + 1280#64 + BitVec.setWidth 64 (BitVec.ofNat 32 (drowOff o.k j))) ?_
    s.regs.rax.toBitVec (fun hwr => ?_)
  · rw [hoffw]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hwr8 : WrOK (s.regs.r14.toBitVec + 1280#64 + BitVec.setWidth 64 (BitVec.ofNat 32 (drowOff o.k j))) 8 := by
    have := hS.sub (1280 + drowOff o.k j) 8 (by omega)
    rwa [show s.regs.r14.toBitVec + BitVec.ofNat 64 (1280 + drowOff o.k j) =
      s.regs.r14.toBitVec + 1280#64 + BitVec.setWidth 64 (BitVec.ofNat 32 (drowOff o.k j)) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this
  xstep 2
  refine wpS_stidx_r7 ?_ hwr hwr8 ?_
  · rw [show BitVec.ofNat 64 Width.W8.bytes = 1#64 from rfl, BitVec.mul_one,
      show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
    simp only [Reg64s.get64]
  xrunH hk
  obtain ⟨hpl, hr26, hact, hcode, -, hlm, hbrace, hatcv, hcvc, hclen, hcnl, h0, henc, hdm, hlt, hsrc, hbp⟩ := hob
  have hw2 : 2 ≤ drowW o.k j := (hrw (drowW o.k j) (by unfold rowWords; rcases hvk with h | h | h <;> simp [h])).1
  obtain ⟨st', henc', hdm', hget, hsame, hlt'⟩ :=
    oenc_word_po (wi' := { g.wi with lr := g.wi.lr.set (drowW o.k j) s.regs.rax.toBitVec }) (w := s.regs.rax.toBitVec)
      hok hj henc hdm hlt hsj hlr hvk hrv
      (fun n hn => ⟨hn64 n hn, by rw [hax, hn]; rfl⟩) (fun b hb => by rw [hax, hb]; rfl)
      (fun b hb => by rw [hax, hb]; rfl) rfl rfl rfl
  have hv4 : drowVk o.k j ≠ 4 := by rcases hvk with h | h | h <;> rw [h] <;> decide
  have hsrc' := src_step_po hsrc hv4 hsame
  have hel' : e < x.L.length := lt_of_nolf_r7 hLA hel hnl
  xcut (.oafter { g with wi := { g.wi with lr := g.wi.lr.set (drowW o.k j) s.regs.rax.toBitVec } }
    { o with c := e, okvs := o.okvs ++ [(descSpell o.k j, v)], seen := o.seen ||| 2 ^ j, st := st' })
  · refine ⟨hfr, linv_lr_r7 hli (by simp) (wd_set_ne_r7 _ _ (by omega)), h12, ⟨hpl, hr26, hact, hcode, hok, hlm,
      hbrace, hatcv, (by show o.cv < e; omega), hel', hnl, ?_, henc', hdm', hlt', hsrc', hbp⟩, h13,
      hom v e (by omega) hel hnl hpv, hdx⟩
    show (wd _ 0).toNat = _
    rw [wd_set_ne_r7 _ _ (by omega)]; exact h0
  · simp only [FMem, PCells, qw, wcells_r7, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, LImg.xcap]
    simp only [qw, LImg.xcap] at hm
    rw [← h14]
    xsep hm
  · simp only [pm]; omega

/-- Region `oafter`: `ps_skip_ws` after a value; `,` and `ps_skip_ws` to `omem`, else to `oend`. -/
theorem r_oafter' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oafter g o) := by
  xenter hk
  obtain ⟨hfr, hli, h12, hob, h13, hca, hdx⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hRd, hstk, hdc⟩ := hfr'
  obtain ⟨hsr, hsw⟩ := stk_acc_r7 hsp hstk hdc
  have hob' := hob
  obtain ⟨hpl, hr26, hact, hcode, hok, hlm, hbrace, hatcv, hcvc, hclen, hcnl, h0, henc, hdm, hlt, hsrc, hbp⟩ :=
    hob'
  simp only [FMem] at hmem ⊢
  xrunH hk
  rw [lend_split_r7 x.base x.L (j := o.c) (by omega)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 o.c, x.L.drop o.c⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdx, lineInv_drop_r7 hLA hcnl⟩
  case hacc => exact rd_drop_r7 hRd (by omega)
  case hstk => exact stk_call_r7 hsp hstk
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨k1, hdx1, hk1, hnl1, hws1, -⟩ := ws_step_pj (L := x.L) (a := o.c) (by omega) hcnl hres
    have hdx1' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 o.c + BitVec.ofNat 64 k1 := hdx1
    simp only [SkipWs.skipWsC]
    xrunH hk
    refine wpS_rd_r7 (a := x.base + BitVec.ofNat 64 o.c) (L := x.L.drop o.c) k1 .W8
      (addr := s'.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx1'
      (fun r1 => ?_)
    have hrd1 : RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hdx1', addr_add_r7]; exact hRd.sub (o.c + k1) 1 (by omega)
    xrunH hk
    ·
      xcut (.oend g o (o.c + k1))
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hRd, hstk, hdc⟩, hli, h12, hob, h13, hca, hws1, by omega, hk1,
          hnl1, ?_⟩
        show s'.regs.rdx.toBitVec = _
        rw [hdx1', addr_add_r7]
      · simp only [FMem]
        rw [lend_split_r7 x.base x.L (j := o.c) (by omega)]
        xsep hm
      · exact pm_le_r7 (by omega) (by omega) (by omega) (by omega)
    · rename_i hc
      rw [byte_drop_r7 hk1] at hc
      have hb44 : x.L[o.c + k1]? = some 0x2C#8 := by
        rw [List.getElem?_eq_getElem hk1]
        first
          | rw [hc]
          | rw [sw32_lit_r7 (by decide) hc]
          | (congr 1; exact hc)
      have hnl1' : 0x0A#8 ∉ x.L.take (o.c + k1 + 1) := nolf_succ_pj hnl1 hb44 (by decide)
      have hk1' : o.c + k1 + 1 ≤ x.L.length := by omega
      rw [lend_drop_split_r7 x.base x.L (i := o.c) (j := o.c + k1 + 1) (by omega) hk1']
      xcallHe hws with (⟨x.base + BitVec.ofNat 64 (o.c + k1 + 1), x.L.drop (o.c + k1 + 1)⟩ : LineArgs)
        (frame := F2)
      case hd => omega
      case hmem =>
        simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal
      case hdf => first | rfl | exact hdf
      case hargs =>
        refine ⟨?_, lineInv_drop_r7 hLA hnl1'⟩
        have e1 : s'.regs.rdx.toBitVec + 1#64 = x.base + BitVec.ofNat 64 (o.c + k1 + 1) := by
          rw [hdx1', addr_add_r7, addr_add_r7, ← Nat.add_assoc]
        first
          | exact e1
          | (show _ = _; rw [← e1]; rfl)
      case hacc => exact rd_drop_r7 hRd hk1'
      case hstk => exact stk_call_r7 hsp hstk
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s2 hres2
        obtain ⟨k2, hdx2, hk2, hnl2, hws2, -⟩ := ws_step_pj (L := x.L) (a := o.c + k1 + 1) hk1' hnl1' hres2
        have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (o.c + k1 + 1) + BitVec.ofNat 64 k2 := hdx2
        simp only [SkipWs.skipWsC]
        xrunH hk
        xcut (.omem g { o with c := o.c + k1 + 1 + k2 })
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hRd, hstk, hdc⟩, hli, h12,
            ⟨hpl, hr26, hact, hcode, hok, hlm, hbrace, hatcv, (by show o.cv < o.c + k1 + 1 + k2; omega), hk2, hnl2, h0, henc, hdm, hlt, hsrc, hbp⟩,
            h13, oconta_comma_pj hca hws1 hb44 hws2 hk2 hnl2, ?_⟩
          show s2.regs.rdx.toBitVec = _
          rw [hdx2', addr_add_r7]
        · simp only [FMem]
          rw [lend_split_r7 x.base x.L (j := o.c) (by omega),
            lend_drop_split_r7 x.base x.L (i := o.c) (j := o.c + k1 + 1) (by omega) hk1']
          xsep hm
        · exact pm_lt_r7 (by omega) (by omega) (by omega)

/-- Region `redo`: `ps_str` on `def`'s safety body (slot 24) into LREC words 9, 10, to `after`. -/
theorem r_redo' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (str : String) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.redo g str) := by
  xenter hk
  obtain ⟨hF, hLI, hR12, hca, hbx, hsi, ⟨cvF2, v, h, hpl, h0, hcv, h6, h7, h8⟩, sb, rest, h24, hsbL, hsbnl, hpsr⟩ :=
    hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  obtain ⟨hsr, hsw⟩ := stk_acc_r7 hsp hstk hdc
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, hDA, hLAcc⟩, hdec, hidx, hgc, hgnl, -⟩ := hLI0
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  have hstrL := strL_r7 hstr
  simp only [FMem, PCells, qw, wcells_r7, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def] at hmem ⊢
  rw [lrecS_r7 _ _ hlr12, ← h14, ← h15, lend_split_r7 x.base x.L (j := sb) hsbL]
  xrunH hk
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 sb, x.L.drop sb, s.regs.r14.toBitVec + 1352#64,
    wd g.wi.lr 9, wd g.wi.lr 10, s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := fr1)
  case hd => omega
  case hmem =>
    simp only [strLC_r7, lendC, strOwn_r7, strQ_r7, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, rfl, lineInv_drop_r7 hLA hsbnl, hLOK.sbuf, hLOK.cap28⟩
    · first
        | exact h24
        | (show g.s24 = _; exact h24)
    · dsimp only [callEntry, Reg64s.set64]
      first
        | (rw [hsi]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
        | simp only [BitVec.add_assoc, BitVec.reduceAdd]
  case hacc =>
    have hW := hLAcc.1
    rw [← h14] at hW
    refine ⟨rd_drop_r7 hrL hsbL, hLAcc.2.2.2.2.2.2, ?_, ?_, hLAcc.2.2.1, ?_⟩
    · exact RdOK.of_wr (hW.sub 1616 8 (by omega))
    · exact hW.sub 1352 16 (by omega)
    · exact RdOK.of_wr (hW.sub 2176 8 (by omega))
  case hstk => exact stk_call_r7 hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    repeat (replace hm' := any_absorb_r7 hm')
    simp only [strLC_r7, lendC, PsStrC16.psStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (gend_r7' h14 h15 hkept hg hm'))
  case hret =>
    intro s' hres
    simp only [strLC_r7, lendC, strQ'_r7]
    refine wpS_open2o_r7 (fun ptr buf' hsr => ?_)
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hLOK.sbuf
      · exact hb
    obtain ⟨hax, hsat⟩ := str_redo_r7 (base := x.base) (L := x.L)
      (wi := { g.wi with lr := set910_r7 g.wi.lr ptr s'.regs.rax.toBitVec, sbuf := buf' }) rfl rfl hpsr hsr rfl rfl
    have hsz := strAt_size_r7 hsat hL64 hsb' hLOK.cap28
    have hpl' := redo_po (wi' := { g.wi with lr := set910_r7 g.wi.lr ptr s'.regs.rax.toBitVec, sbuf := buf' })
      (ptr := ptr) h0 hcv h6 h7 h8 hlr12 rfl hsat hsz
    rw [set910_eq_r7 hlr12, ← hax] at hpl'
    xrunH hk
    xcut (.after { g with wi := { g.wi with lr := set910_r7 g.wi.lr ptr s'.regs.rax.toBitVec, sbuf := buf' } })
    · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, hca, hbx⟩
      · exact linv_mk_r7 _ _ _ _ _ _ hLI rfl { hLOK with lr := rfl, sbuf := hsb' } hLAcc hdec
          ⟨fun a b => hidx.1 a b, fun a => hidx.2 a⟩ hgc hgnl
      · rw [hpl]; exact hpl'
    · simp only [FMem, PCells, qw, wcells_r7, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, set910_r7,
        pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, LImg.xcap]
      simp only [strOwn_r7, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, Reg64s.get64, afterCall, LImg.xcap] at hm
      rw [lend_split_r7 x.base x.L (j := sb) hsbL, ← h14, ← h15]
      xsep hm
    · show pm V cap pre x g.c 28 < pm V cap pre x g.c 40
      unfold pm; omega

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
