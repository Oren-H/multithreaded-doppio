import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PsNat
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
  rw [take1_of_lt (by simp only [List.length_drop]; lia), wob8_r1]
  simp only [List.getElem_drop]

theorem rd_drop_r1 {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by lia)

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
  · rw [List.getElem?_drop, show i + (eL - i) = eL by lia, heL]
  · rw [List.length_drop]; lia
  · rw [List.length_drop]; lia

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r1 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (_hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
/-- The lend of the line after `c`, split at `n` more bytes. -/
theorem lend_resplit_r1 (b : BitVec 64) (L : List (BitVec 8)) {c n : Nat} (h : c + n ≤ L.length) :
    ((b + BitVec.ofNat 64 c) ↦ᵣ L.drop c) =
      (((b + BitVec.ofNat 64 c) ↦ᵣ (L.drop c).take n) ∗ ((b + BitVec.ofNat 64 (c + n)) ↦ᵣ L.drop (c + n))) := by
  rw [lend_split_r1 _ _ (j := n) (by simp only [List.length_drop]; lia), addr_add_r1, List.drop_drop]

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
  obtain ⟨a1, a2⟩ := halves_pk (4 * r + 2) hM (by lia)
  have e1 : a + 16#64 = PgTables.keysAddr + BitVec.ofNat 64 (8 * (4 * r + 2)) := by
    rw [ha, show 8 * (4 * r + 2) = 32 * r + 16 by lia, ← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (32 * r) = X
    generalize PgTables.keysAddr = Y
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : a + 20#64 = PgTables.keysAddr + BitVec.ofNat 64 (8 * (4 * r + 2) + 4) := by
    rw [ha, show 8 * (4 * r + 2) + 4 = 32 * r + 20 by lia, ← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (32 * r) = X
    generalize PgTables.keysAddr = Y
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [← e1] at a1
  rw [← e2] at a2
  exact h a1 a2

/-- A 4-byte read of a line key's row at byte `o`. -/
theorem keyrow_rdok_r1 {r o : Nat} (hr : r < 27) (ho : o + 4 ≤ 32)
    (hrK : RdOK PgTables.keysAddr (8 * PgTables.keysW.length)) :
    RdOK (BitVec.ofNat 64 (32 * r) + PgTables.keysAddr + BitVec.ofNat 64 o) 4 := by
  have h := hrK.sub (32 * r + o) 4 (by rw [PgTables.keysW_length]; lia)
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
    · rw [wd_set1_r1 _ _ (by lia)]; exact h.2 j h2 h12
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
  lia

omit [XHost] in
theorem keyAct_lt_r1 (r : Nat) : keyAct r < 2 ^ 32 := Nat.mod_lt _ (by decide)

omit [XHost] in
theorem keyCode_lt_r1 (r : Nat) : keyCode r < 2 ^ 32 := by
  unfold keyCode
  have := (PgTables.keysW.getD (4 * r + 2) 0#64).isLt
  lia

omit [XHost] in
theorem act_eq1_r1 {r : Nat} (h : BitVec.ofNat 32 (keyAct r) = 1#32) : keyAct r = 1 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  have := keyAct_lt_r1 r
  lia

omit [XHost] in
theorem act_ne1_r1 {r : Nat} (h : (BitVec.ofNat 32 (keyAct r) == 1#32) = false) : keyAct r ≠ 1 := by
  intro h1; rw [h1] at h; exact absurd h (by decide)

omit [XHost] in
theorem idxCode_le_r1 (i : Option (IdxKey × Nat)) : idxCode i ≤ 3 := by
  rcases i with _ | ⟨_ | _ | _, _⟩ <;> simp [idxCode]

omit [XHost] in
theorem idx_none_r1 {i : Option (IdxKey × Nat)} (h : idxCode i = 0) : i = none := by
  rcases i with _ | ⟨_ | _ | _, _⟩ <;> simp_all [idxCode]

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

omit [XHost] in
theorem nat_num_r1 (v : Nat) : (ConLeche.Json.num (v : Int)).nat? = some v := by
  simp [ConLeche.Json.nat?]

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
  · lia

omit [XHost] in
theorem shl5_r1 {r : Nat} (hr : r < 27) : BitVec.ofNat 64 r <<< 5 = BitVec.ofNat 64 (32 * r) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by lia : r < 2 ^ 64)]
  lia

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
