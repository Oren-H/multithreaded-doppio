import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PsNat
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

omit [XHost] in
/-- The lend of the line, split at an offset. -/
theorem lend_split_r1 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

omit [XHost] in
theorem addr_add_r1 (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- A load from read-only bytes inside the memory assertion of a WP goal. -/
theorem wpS_rd_r1 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

omit [XHost] in
theorem wob8_r1 (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

omit [XHost] in
theorem byte_drop_r1 {L : List (BitVec 8)} {e kk : Nat} (h : e + kk < L.length) :
    wordOfBytes Width.W8 (List.take 1 (List.drop kk (List.drop e L))) = L[e + kk] := by
  rw [take1_of_lt (by simp only [List.length_drop]; omega), wob8_r1]
  simp only [List.getElem_drop]

theorem rd_drop_r1 {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by omega)

omit [XHost] in
/-- The line invariant from a cursor with no LF before it. -/
theorem lineInv_drop_r1 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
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

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r1 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (_hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- The measure falls when the cursor moves forward (any ranks below `K`). -/
theorem pm_lt_r1 {x : RArgs V cap pre} {a b ra rb : Nat} (hab : a < b) (hb : b ≤ x.L.length + 1)
    (hra : ra < K V cap pre x) : pm V cap pre x b ra < pm V cap pre x a rb := by
  unfold pm
  have h1 : x.L.length + 1 - b < x.L.length + 1 - a := by omega
  have := lex_lt_of_lt (W := K V cap pre x) (r := rb) hra h1
  simpa [lex] using this

/-- The measure falls when the cursor stays or moves forward and the rank falls. -/
theorem pm_le_r1 {x : RArgs V cap pre} {a b ra rb : Nat} (hab : a ≤ b) (hr : ra < rb) :
    pm V cap pre x b ra < pm V cap pre x a rb := by
  unfold pm
  have h1 : (x.L.length + 1 - b) * K V cap pre x ≤ (x.L.length + 1 - a) * K V cap pre x :=
    Nat.mul_le_mul_right _ (by omega)
  omega

omit [XHost] in
/-- The lend of the line after `c`, split at `n` more bytes. -/
theorem lend_resplit_r1 (b : BitVec 64) (L : List (BitVec 8)) {c n : Nat} (h : c + n ≤ L.length) :
    ((b + BitVec.ofNat 64 c) ↦ᵣ L.drop c) =
      (((b + BitVec.ofNat 64 c) ↦ᵣ (L.drop c).take n) ∗ ((b + BitVec.ofNat 64 (c + n)) ↦ᵣ L.drop (c + n))) := by
  rw [lend_split_r1 _ _ (j := n) (by simp only [List.length_drop]; omega), addr_add_r1, List.drop_drop]

/-- The read-only data but the line keys' table. -/
def roRest_r1 : SepProp :=
  ((PgTables.descAddr ↦₆₄ᵣ* PgTables.descW) ∗ (PgTables.binfoAddr ↦₆₄ᵣ* PgTables.binfoW) ∗
    (PgTables.hstrAddr ↦₆₄ᵣ* PgTables.hstrW) ∗ (PgTables.hregAddr ↦₆₄ᵣ* PgTables.hregW)) ∗
    (PsStr.clsAddr ↦ᵣ PsStr.clsBytes) ∗ Desc.DescImg

/-- The read-only data: the line keys' table first. -/
theorem ro_split_r1 : (W cap pre).ro = ((PgTables.keysAddr ↦₆₄ᵣ* PgTables.keysW) ∗ roRest_r1) := by
  show LRo = _
  rw [LRo_def, PgTables.TabImg_def, roRest_r1, sepConj_assoc]

/-- The two 32-bit loads of a line key's row (`movl 16(%rbp)`, `movl 20(%rbp)`, `rbp` the row's address). -/
theorem wpS_keyrow_r1 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {r : Nat} (hr : r < 27)
    (hM : M ⊢ (PgTables.keysAddr ↦₆₄ᵣ* PgTables.keysW) ∗ F) {a : BitVec 64}
    (ha : a = BitVec.ofNat 64 (32 * r) + PgTables.keysAddr)
    (h : X86WP.MemRd (Satisfies M) (a + 16#64) .W32 (BitVec.ofNat 32 (keyAct r)) →
      X86WP.MemRd (Satisfies M) (a + 20#64) .W32 (BitVec.ofNat 32 (keyCode r)) → wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := by
  have hl := PgTables.keysW_length
  obtain ⟨a1, a2⟩ := halves_pk (4 * r + 2) hM (by omega)
  have e1 : a + 16#64 = PgTables.keysAddr + BitVec.ofNat 64 (8 * (4 * r + 2)) := by
    rw [ha, show 8 * (4 * r + 2) = 32 * r + 16 by omega, ← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (32 * r) = X
    generalize PgTables.keysAddr = Y
    bv_omega
  have e2 : a + 20#64 = PgTables.keysAddr + BitVec.ofNat 64 (8 * (4 * r + 2) + 4) := by
    rw [ha, show 8 * (4 * r + 2) + 4 = 32 * r + 20 by omega, ← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (32 * r) = X
    generalize PgTables.keysAddr = Y
    bv_omega
  rw [← e1] at a1
  rw [← e2] at a2
  exact h a1 a2

/-- A 4-byte read of a line key's row at byte `o`. -/
theorem keyrow_rdok_r1 {r o : Nat} (hr : r < 27) (ho : o + 4 ≤ 32)
    (hrK : RdOK PgTables.keysAddr (8 * PgTables.keysW.length)) :
    RdOK (BitVec.ofNat 64 (32 * r) + PgTables.keysAddr + BitVec.ofNat 64 o) 4 := by
  have h := hrK.sub (32 * r + o) 4 (by rw [PgTables.keysW_length]; omega)
  have e : BitVec.ofNat 64 (32 * r) + PgTables.keysAddr + BitVec.ofNat 64 o =
      PgTables.keysAddr + BitVec.ofNat 64 (32 * r + o) := by
    rw [← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (32 * r) = X
    generalize BitVec.ofNat 64 o = Z
    generalize PgTables.keysAddr = Y
    rw [BitVec.add_comm X Y, BitVec.add_assoc]
  rw [e]; exact h

omit [XHost] in
theorem wd_set1_r1 (lr : List (BitVec 64)) (w : BitVec 64) {j : Nat} (hj : j ≠ 1) :
    PgLine.wd (lr.set 1 w) j = PgLine.wd lr j := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]

omit [XHost] in
theorem wn_set1_r1 (lr : List (BitVec 64)) (w : BitVec 64) {j : Nat} (hj : j ≠ 1) :
    PgLine.wn (lr.set 1 w) j = PgLine.wn lr j := by
  simp only [PgLine.wn, wd_set1_r1 lr w hj]

omit [XHost] in
/-- `PlAt` does not read LREC word 1 (the inductive record reads it as 0). -/
theorem plAt_set1_r1 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {w : BitVec 64}
    {pl : LinePayload} (h : PlAt base L wi lr pl) :
    PlAt base L { wi with lr := lr.set 1 w } (lr.set 1 w) pl := by
  cases pl
  case absent =>
    refine ⟨?_, fun j h2 h12 => ?_⟩
    · rw [wn_set1_r1 _ _ (by decide)]; exact h.1
    · rw [wd_set1_r1 _ _ (by omega)]; exact h.2 j h2 h12
  case decl d =>
    cases d
    case ind ts cs rs =>
      refine ⟨by rw [wn_set1_r1 _ _ (by decide)]; exact h.1, ?_⟩
      obtain ⟨-, ⟨hl, h1, h2⟩⟩ := h
      refine ⟨by rw [List.length_set]; exact hl, ?_, ?_⟩
      · rw [List.set_set]; exact h1
      · rw [List.set_set]; exact h2
    all_goals (simp (disch := decide) only [PlAt, CVAt, wn_set1_r1, wd_set1_r1]; exact h)
  all_goals (try (rename_i r; cases r)) <;> (simp (disch := decide) only [PlAt, wn_set1_r1, wd_set1_r1]; exact h)

omit [XHost] in
theorem sw_r1 {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem keyAct_lt_r1 (r : Nat) : keyAct r < 2 ^ 32 := Nat.mod_lt _ (by decide)

omit [XHost] in
theorem keyCode_lt_r1 (r : Nat) : keyCode r < 2 ^ 32 := by
  unfold keyCode
  have := (PgTables.keysW.getD (4 * r + 2) 0#64).isLt
  omega

omit [XHost] in
theorem act_eq1_r1 {r : Nat} (h : BitVec.ofNat 32 (keyAct r) = 1#32) : keyAct r = 1 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  have := keyAct_lt_r1 r
  omega

omit [XHost] in
theorem act_ne1_r1 {r : Nat} (h : (BitVec.ofNat 32 (keyAct r) == 1#32) = false) : keyAct r ≠ 1 := by
  intro h1; rw [h1] at h; exact absurd h (by decide)

omit [XHost] in
theorem idxCode_le_r1 (i : Option (IdxKey × Nat)) : idxCode i ≤ 3 := by
  rcases i with _ | ⟨_ | _ | _, _⟩ <;> simp [idxCode]

omit [XHost] in
theorem idx_none_r1 {i : Option (IdxKey × Nat)} (h : idxCode i = 0) : i = none := by
  rcases i with _ | ⟨_ | _ | _, _⟩ <;> simp_all [idxCode]

omit [XHost] in
/-- `testl $3, %r12d` with r12 = the index code and the call's flags: zero only for no index key. -/
theorem r12_and3_r1 {c : Nat} (hc : c ≤ 3) {f : Nat} (hf : f < 4)
    (h : BitVec.setWidth 32 (BitVec.ofNat 64 (c + 256 * f)) &&& 3#32 = 0#32) : c = 0 := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> revert h <;> decide

omit [XHost] in
/-- `orl %ecx, %r12d` with no index key yet and ecx = the index key's code. -/
theorem r12_or_r1 {kc : Nat} (hk1 : 1 ≤ kc) (hk3 : kc ≤ 3) {f : Nat} (hf : f < 4) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (0 + 256 * f)) ||| BitVec.ofNat 32 kc) =
      BitVec.ofNat 64 (kc + 256 * f) := by
  rcases (by omega : kc = 1 ∨ kc = 2 ∨ kc = 3) with rfl | rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> decide

/-- LCellsC but LREC: `LCells`' other cells and the word `S + 2176` holding `cap`. -/
def LRest_r1 (cap : Nat) (S : BitVec 64) (wi : LImg) : SepProp :=
  (Obj.ObjCells S wi.c ∗ ((S + 752#64) ↦₆₄ wi.c.LA.b) ∗ ((S + 776#64) ↦₆₄ wi.c.IA.b) ∗
    ((S + 800#64) ↦₆₄ wi.c.RA.b) ∗ ((S + 1616#64) ↦₆₄ wi.sbase) ∗ (wi.sbase ↦ₛ wi.sbuf) ∗
    ((S + 680#64) ↦₆₄ wi.xB) ∗ ((S + 688#64) ↦₆₄ wi.xlim) ∗ memRegion wi.xB wi.xcap ∗ LitCell S wi.lit ∗
    ((S + 824#64) ↦₆₄ wi.ob) ∗ ((S + 832#64) ↦₆₄ (wi.ob + BitVec.ofNat 64 (8 * wi.ow.length))) ∗
    (wi.ob ↦₆₄* wi.ow)) ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap)

omit [XHost] in
/-- The capped cells with LREC apart. -/
theorem lcellsC_r1 (S : BitVec 64) (wi : LImg) :
    LCellsC cap S wi = (((S + 1280#64) ↦₆₄* wi.lr) ∗ LRest_r1 cap S wi) := by
  rw [LCellsC_def, LCells_def, LRest_r1, sepConj_assoc]

/-- The parse state's cells with LREC apart. -/
theorem pcells_r1 (x : RArgs V cap pre) (B S : BitVec 64) (wi : LImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S x.q.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ (((S + 1280#64) ↦₆₄* wi.lr) ∗ LRest_r1 cap S wi))) := by
  have e : PCells V (W cap pre) B S (qw V cap pre x wi) =
      ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S x.q.ids)) ∗
        (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl
  rw [e, lcellsC_r1]

omit [XHost] in
/-- `LRest_r1` does not read LREC. -/
theorem lrest_set_r1 (S : BitVec 64) (wi : LImg) (l : List (BitVec 64)) :
    LRest_r1 cap S { wi with lr := l } = LRest_r1 cap S wi := rfl

omit [XHost] in
theorem len12_r1 {l : List (BitVec 64)} (h : l.length = 12) :
    ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11, l = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] := by
  match l, h with
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11], _ => exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, rfl⟩

omit [XHost] in
theorem lrec_cells_r1 (r l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64) :
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1288#64) ↦₆₄ l1) ∗ ((r + 1296#64) ↦₆₄ l2) ∗ ((r + 1304#64) ↦₆₄ l3) ∗
      ((r + 1312#64) ↦₆₄ l4) ∗ ((r + 1320#64) ↦₆₄ l5) ∗ ((r + 1328#64) ↦₆₄ l6) ∗ ((r + 1336#64) ↦₆₄ l7) ∗
      ((r + 1344#64) ↦₆₄ l8) ∗ ((r + 1352#64) ↦₆₄ l9) ∗ ((r + 1360#64) ↦₆₄ l10) ∗ ((r + 1368#64) ↦₆₄ l11)) =
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1280#64 + 8#64) ↦₆₄ l1) ∗ ((r + 1280#64 + 16#64) ↦₆₄ l2) ∗
      ((r + 1280#64 + 24#64) ↦₆₄ l3) ∗ ((r + 1280#64 + 32#64) ↦₆₄ l4) ∗ ((r + 1280#64 + 40#64) ↦₆₄ l5) ∗
      ((r + 1280#64 + 48#64) ↦₆₄ l6) ∗ ((r + 1280#64 + 56#64) ↦₆₄ l7) ∗ ((r + 1280#64 + 64#64) ↦₆₄ l8) ∗
      ((r + 1280#64 + 72#64) ↦₆₄ l9) ∗ ((r + 1280#64 + 80#64) ↦₆₄ l10) ∗ ((r + 1280#64 + 88#64) ↦₆₄ l11)) := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem pok_lr_r1 {x : RArgs V cap pre} {p : PState} {wi : LImg} {lr' : List (BitVec 64)}
    (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12) :
    POK V (W cap pre) p (qw V cap pre x { wi with lr := lr' }) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, { h4 with lr := hl }⟩

theorem pacc_lr_r1 {x : RArgs V cap pre} {B S : BitVec 64} {wi : LImg} {lr' : List (BitVec 64)}
    (h : PAcc V (W cap pre) B S (qw V cap pre x wi)) : PAcc V (W cap pre) B S (qw V cap pre x { wi with lr := lr' }) := h

omit [XHost] in
theorem nat_num_r1 (v : Nat) : (ConLeche.Json.num (v : Int)).nat? = some v := by
  simp [ConLeche.Json.nat?]

/-- A give-up of `pg_line` at a give-up label reached at `st` (`r14`, `r15`, DF, the constants as at `t`). -/
theorem pg_give_r1' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r1' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩, hm⟩

omit [XHost] in
theorem give_mem_r1 {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_r1 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r1 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r1 " ident : tactic
macro_rules
  | `(tactic| xdrop_r1 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r1 $h; xdrop_r1 h'))

omit [XHost] in
/-- No LF before `i` in a line: `i` is below the line's length. -/
theorem lt_of_nolf_r1 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) : i < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := h
  rcases Nat.lt_or_ge eL i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨eL, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h' => absurd h h'), heL]⟩
  · omega

omit [XHost] in
theorem shl5_r1 {r : Nat} (hr : r < 27) : BitVec.ofNat 64 r <<< 5 = BitVec.ofNat 64 (32 * r) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
  omega

theorem r_member' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.member g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hco, hbx⟩ := hpre
  have hinv' := hinv
  obtain ⟨hok, hacc, hdec, hw1, hcl, hno, hkp⟩ := hinv'
  have hrK : RdOK PgTables.keysAddr (8 * PgTables.keysW.length) := by
    rw [PgTables.keysW_length]; exact hacc.2.2.2.2.2.2.2.2.2.1.1
  simp only [FMem] at hmem ⊢
  rw [lend_split_r1 x.base x.L (j := g.c) (by omega), ro_split_r1]
  xrunH hk
  xcallHe hkey with (⟨x.base + BitVec.ofNat 64 g.c, x.L.drop g.c, PgTables.keysAddr, PgTables.keysW, 27⟩ : Key.Args)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    have := PgTables.keysW_length
    refine ⟨hbx, lineInv_drop_r1 hLA hno, rfl, ?_, ?_, ?_⟩
    · show (27#64 : BitVec 64).toNat % 2 ^ 32 = 27
      rfl
    · show (27 : Nat) < 2 ^ 31
      omega
    · show 4 * 27 ≤ PgTables.keysW.length
      omega
  case hacc => exact ⟨rd_drop_r1 hrL (by omega), hrK⟩
  case hstk => exact stk_call_r1 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r1' h14 h15 hkept hends (by xdrop_r1 hm')))
  case hret =>
    intro s1 hres1
    obtain ⟨n, cs, r, hdx1, hax1, hr, hn2, hnl, hnoN, hq, hps, hpv, hlet, hlen, hpk⟩ :=
      key_step_pj (L := x.L) (a := g.c) rfl (by omega) hno hres1
    have hdx1' : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g.c + BitVec.ofNat 64 n := hdx1
    have hax1' : s1.regs.rax.toBitVec = BitVec.ofNat 64 r := hax1
    have hr' : r < 27 := hr
    have hnL : g.c + n < x.L.length := lt_of_nolf_r1 hLA hnoN
    simp only [Key.keyC]
    rw [lend_resplit_r1 x.base x.L (c := g.c) (n := n) (by omega)]
    xrunH hk
    xcallHe hws with (⟨x.base + BitVec.ofNat 64 (g.c + n), x.L.drop (g.c + n)⟩ : LineArgs) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r1 hLA hnoN⟩
      show s1.regs.rdx.toBitVec = _
      rw [hdx1', addr_add_r1]
    case hacc => exact rd_drop_r1 hrL (by omega)
    case hstk => exact stk_call_r1 hsp hstk hdc
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres2
      obtain ⟨k1, hdx2, hkl2, hnoK2, hsk2, -⟩ := ws_step_pj (by omega) hnoN hres2
      have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (g.c + n) + BitVec.ofNat 64 k1 := hdx2
      simp only [SkipWs.skipWsC]
      xrunH hk
      refine wpS_rd_r1 (a := x.base + BitVec.ofNat 64 (g.c + n)) (L := x.L.drop (g.c + n)) k1 .W8
        (addr := s2.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx2'
        (fun r2 => ?_)
      have hrd2 : RdOK s2.regs.rdx.toBitVec 1 := by
        rw [hdx2', addr_add_r1]; exact hrL.sub (g.c + n + k1) 1 (by omega)
      xrunH hk
      ·
        xend
        exact pg_give_r1' h14 h15 rfl hkept (by have h1 := give_mem_r1 hm; xdrop_r1 h1)
      · rename_i hc
        rw [byte_drop_r1 hkl2] at hc
        have hb2 : x.L[g.c + n + k1]? = some 0x3A#8 := by rw [List.getElem?_eq_getElem hkl2, hc]
        have hno2 : 0x0A#8 ∉ x.L.take (g.c + n + k1 + 1) := nolf_succ_pj hnoK2 hb2 (by decide)
        rw [lend_resplit_r1 x.base x.L (c := g.c + n) (n := k1 + 1) (by omega), ← Nat.add_assoc]
        xcallHe hws with (⟨x.base + BitVec.ofNat 64 (g.c + n + k1 + 1), x.L.drop (g.c + n + k1 + 1)⟩ : LineArgs)
          (frame := F3)
        case hd => omega
        case hmem =>
          simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          refine ⟨?_, lineInv_drop_r1 hLA hno2⟩
          show s2.regs.rdx.toBitVec + 1#64 = _
          rw [hdx2', addr_add_r1, addr_add_r1, ← Nat.add_assoc]
        case hacc => exact rd_drop_r1 hrL (by omega)
        case hstk => exact stk_call_r1 hsp hstk hdc
        case hend => intro _ _ _ h; exact h.elim
        case hret =>
          intro s3 hres3
          obtain ⟨k2, hdx3, hkl3, hnoK3, hsk3, -⟩ := ws_step_pj (by omega) hno2 hres3
          have hdx3' : s3.regs.rdx.toBitVec =
              x.base + BitVec.ofNat 64 (g.c + n + k1 + 1) + BitVec.ofNat 64 k2 := hdx3
          simp only [SkipWs.skipWsC]
          have ha5 : s1.regs.rax.toBitVec <<< 5 + PgTables.keysAddr =
              BitVec.ofNat 64 (32 * r) + PgTables.keysAddr := by rw [hax1', shl5_r1 hr']
          have hrd16 := keyrow_rdok_r1 (r := r) (o := 16) hr' (by omega) hrK
          rw [← ha5] at hrd16
          have hrd20 := keyrow_rdok_r1 (r := r) (o := 20) hr' (by omega) hrK
          rw [← ha5] at hrd20
          refine wpS_keyrow_r1 hr' (by xent) ha5 (fun ra1 ra2 => ?_)
          have hks : String.ofList cs = keySpell r := keySpell_pk hr' hlet hlen hpk
          rw [hks] at hps
          obtain ⟨hlm, hwsv⟩ := lmem_key_pj hco hps hq hsk2 hb2 hsk3 hkl3 hnoK3 ⟨by omega, by omega, by omega⟩
          xrunH hk
          ·
            rename_i hne
            have hne1 := act_ne1_r1 hne
            xcut (.payload g r (g.c + n + k1 + 1 + k2))
            · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hr', hne1, hlm,
                by omega, ⟨hkl3, hnoK3, hwsv⟩, ?_, ?_, ?_, ?_⟩
              · show BitVec.setWidth 64 (BitVec.ofNat 32 (keyAct r)) = _
                exact sw_r1 (keyAct_lt_r1 r)
              · show BitVec.setWidth 64 (BitVec.ofNat 32 (keyCode r)) = _
                exact sw_r1 (keyCode_lt_r1 r)
              · show s3.regs.rdx.toBitVec = _
                rw [hdx3', addr_add_r1]
              · show s1.regs.rax.toBitVec <<< 5 + PgTables.keysAddr = _
                rw [ha5, BitVec.add_comm]
            · simp only [FMem]
              rw [lend_split_r1 x.base x.L (j := g.c) (by omega), lend_resplit_r1 x.base x.L (c := g.c) (n := n) (by omega),
                lend_resplit_r1 x.base x.L (c := g.c + n) (n := k1 + 1) (by omega), ← Nat.add_assoc, ro_split_r1]
              xsep hm
            · exact pm_lt_r1 (by omega) (by omega) (by unfold K; omega)
          ·
            xend
            exact pg_give_r1' h14 h15 rfl hkept (by have h1 := give_mem_r1 hm; xdrop_r1 h1)
          ·
            rename_i hact0 _ hz _
            have hact := act_eq1_r1 hact0
            rw [h12] at hz
            have hidx0 := r12_and3_r1 (idxCode_le_r1 g.idx) x.fl_lt hz
            have hnone := idx_none_r1 hidx0
            rw [lend_resplit_r1 x.base x.L (c := g.c + n + k1 + 1) (n := k2) (by omega)]
            xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (g.c + n + k1 + 1 + k2), x.L.drop (g.c + n + k1 + 1 + k2)⟩ :
                LineArgs) (frame := F4)
            case hd => omega
            case hmem =>
              simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              xent
            case hal => exact hal
            case hdf => rfl
            case hargs =>
              refine ⟨?_, lineInv_drop_r1 hLA hnoK3⟩
              show s3.regs.rdx.toBitVec = _
              rw [hdx3', addr_add_r1]
            case hacc => exact rd_drop_r1 hrL (by omega)
            case hstk => exact stk_call_r1 hsp hstk hdc
            case hend =>
              intro ra' a' s' hends hm'
              exact Runs.done (Or.inl (pg_end_r1' h14 h15 hkept hends (by xdrop_r1 hm')))
            case hret =>
              intro s5 hres5
              obtain ⟨nn, v, hdx5, hax5, hv, hnn, hcvn, hnoN5, hpv5⟩ := nat_step_pj (by omega) hnoK3 hres5.1
              have hdx5' : s5.regs.rdx.toBitVec =
                  x.base + BitVec.ofNat 64 (g.c + n + k1 + 1 + k2) + BitVec.ofNat 64 nn := hdx5
              have hax5' : s5.regs.rax.toBitVec = BitVec.ofNat 64 v := hax5
              have hlr : g.wi.lr.length = 12 := hok.2.2.2.lr
              have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
                rw [h14]; exact hacc.2.2.2.2.1.sub 1280 96 (by omega)
              obtain ⟨hdecv, hlc, hk1, hk3⟩ := line_idx_pk hr' hact (nat_num_r1 v) g.pl
              have hv64 : v < 2 ^ 64 := by omega
              obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlrE⟩ := len12_r1 hlr
              have hset : [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] =
                  g.wi.lr.set 1 s5.regs.rax.toBitVec := by rw [hlrE]; rfl
              simp only [PsNat.psNatC]
              rw [pcells_r1 x t.regs.r15.toBitVec t.regs.r14.toBitVec g.wi, ← h14, hlrE]
              simp only [pointsToWords64_cons, pointsToWords64_nil]
              xnormt
              xrunH hk
              rw [lrec_cells_r1 s.regs.r14.toBitVec]
              generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
              xrunH hk
              xcut (.rdx
                { g with
                  c := g.c + n + k1 + 1 + k2 + nn, kvs := g.kvs ++ [(keySpell r, .num (v : Int))],
                  idx := some (ikOf (keyCode r), v),
                  wi := { g.wi with lr := [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] } })
              · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
                  ⟨pok_lr_r1 hok rfl, pacc_lr_r1 hacc, ?_, ⟨?_, fun h => by simp at h⟩, lt_of_nolf_r1 hLA hnoN5,
                    hnoN5, hkp⟩, ?_, ?_⟩, hlm (.num (v : Int)) (g.c + n + k1 + 1 + k2 + nn) (by omega) hcvn hnoN5 hpv5, ?_⟩
                · show decodeLineMembers (g.kvs ++ [(keySpell r, .num (v : Int))]) none .absent =
                    .ok (some (ikOf (keyCode r), v), g.pl)
                  rw [dlm_append_pj, hdec]
                  show decodeLineMember (keySpell r) (.num (v : Int)) g.idx g.pl = _
                  rw [hnone]
                  exact hdecv
                · intro _ _
                  show (s5.regs.rax.toBitVec).toNat = v
                  rw [hax5', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
                · show PlAt x.base x.L { g.wi with lr := [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] }
                    [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] g.pl
                  rw [hset]
                  exact plAt_set1_r1 hpl
                · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec ||| BitVec.ofNat 32 (keyCode r)) =
                    BitVec.ofNat 64 (idxCode (some (ikOf (keyCode r), v)) + 256 * x.fl)
                  rw [h12, hidx0, hlc]
                  exact r12_or_r1 hk1 hk3 x.fl_lt
                · show s5.regs.rdx.toBitVec = _
                  rw [hdx5', addr_add_r1]
              · simp only [FMem, pcells_r1, lrest_set_r1, pointsToWords64_cons, pointsToWords64_nil]
                xnormt
                rw [← h14, lrec_cells_r1, hlq, lend_split_r1 x.base x.L (j := g.c) (by omega),
                  lend_resplit_r1 x.base x.L (c := g.c) (n := n) (by omega),
                  lend_resplit_r1 x.base x.L (c := g.c + n) (n := k1 + 1) (by omega), ← Nat.add_assoc,
                  lend_resplit_r1 x.base x.L (c := g.c + n + k1 + 1) (n := k2) (by omega), ro_split_r1]
                xsep hm
              · exact pm_lt_r1 (by omega) (by omega) (by unfold K; omega)

theorem r_rdx' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.rdx g) := by
  xenter hk
  obtain ⟨hall, hca, hdx⟩ := hpre
  xrunH hk
  xcut (.after g)
  · exact ⟨hall, hca, hdx⟩
  · exact hm
  · simp only [pm]; omega

theorem r_after' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.after g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hca, hbx⟩ := hpre
  have hinv' := hinv
  obtain ⟨hok, hacc, hdec, hw1, hcl, hno, hkp⟩ := hinv'
  simp only [FMem] at hmem ⊢
  xrunH hk
  rw [lend_split_r1 x.base x.L (j := g.c) (by omega)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 g.c, x.L.drop g.c⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hbx, lineInv_drop_r1 hLA hno⟩
  case hacc => exact rd_drop_r1 hrL (by omega)
  case hstk => exact stk_call_r1 hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨kk, hdx, hkl, hnoK, hsk, -⟩ := ws_step_pj (by omega) hno hres
    have hdx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g.c + BitVec.ofNat 64 kk := hdx
    simp only [SkipWs.skipWsC]
    xrunH hk
    refine wpS_rd_r1 (a := x.base + BitVec.ofNat 64 g.c) (L := x.L.drop g.c) kk .W8
      (addr := s'.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx'
      (fun r1 => ?_)
    have hrd1 : RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hdx', addr_add_r1]; exact hrL.sub (g.c + kk) 1 (by omega)
    have hdc1 : g.c + kk < x.L.length := hkl
    xrunH hk
    ·
      rename_i hc
      rw [byte_drop_r1 hkl] at hc
      xcut (.lend g (g.c + kk))
      · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hca, hsk, by omega, hkl,
          hnoK, ?_⟩
        show s'.regs.rdx.toBitVec = _
        rw [hdx', addr_add_r1]
      · simp only [FMem]
        rw [lend_split_r1 x.base x.L (j := g.c) (by omega)]
        xsep hm
      · exact pm_le_r1 (by omega) (by omega)
    ·
      rename_i hc
      rw [byte_drop_r1 hkl] at hc
      have hb1 : x.L[g.c + kk]? = some 0x2C#8 := by rw [List.getElem?_eq_getElem hkl, hc]
      have hno1 : 0x0A#8 ∉ x.L.take (g.c + kk + 1) := nolf_succ_pj hnoK hb1 (by decide)
      have e1 : ((x.base + BitVec.ofNat 64 g.c) ↦ᵣ x.L.drop g.c) =
          (((x.base + BitVec.ofNat 64 g.c) ↦ᵣ (x.L.drop g.c).take (kk + 1)) ∗
            ((x.base + BitVec.ofNat 64 (g.c + kk + 1)) ↦ᵣ x.L.drop (g.c + kk + 1))) := by
        rw [lend_split_r1 _ _ (j := kk + 1) (by simp only [List.length_drop]; omega), addr_add_r1, List.drop_drop,
          ← Nat.add_assoc]
      rw [e1]
      xcallHe hws with (⟨x.base + BitVec.ofNat 64 (g.c + kk + 1), x.L.drop (g.c + kk + 1)⟩ : LineArgs)
        (frame := F2)
      case hd => omega
      case hmem =>
        simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, lineInv_drop_r1 hLA hno1⟩
        show s'.regs.rdx.toBitVec + 1#64 = _
        rw [hdx', addr_add_r1, addr_add_r1, ← Nat.add_assoc]
      case hacc => exact rd_drop_r1 hrL (by omega)
      case hstk => exact stk_call_r1 hsp hstk hdc
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s2 hres2
        obtain ⟨kk2, hdx2, hkl2, hnoK2, hsk2, -⟩ := ws_step_pj (by omega) hno1 hres2
        have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (g.c + kk + 1) + BitVec.ofNat 64 kk2 := hdx2
        simp only [SkipWs.skipWsC]
        xrunH hk
        xcut (.member { g with c := g.c + kk + 1 + kk2 })
        · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
            ⟨hok, hacc, hdec, hw1, hkl2, hnoK2, hkp⟩, hpl, h12⟩,
            lconta_comma_pj hca hsk hb1 hsk2 hkl2 hnoK2, ?_⟩
          show s2.regs.rdx.toBitVec = _
          rw [hdx2', addr_add_r1]
        · simp only [FMem]
          rw [lend_split_r1 x.base x.L (j := g.c) (by omega), e1]
          xsep hm
        · exact pm_lt_r1 (by omega) (by omega) (by unfold K; omega)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
