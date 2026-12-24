import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## Helpers (suffix `_hd`) -/

omit [XHost] in
theorem lend_split_hd (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

omit [XHost] in
theorem addr_add_hd (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem wpS_rd_hd {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

omit [XHost] in
theorem wob8_hd (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

theorem rd_drop_hd {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by lia)

omit [XHost] in
theorem lineInv_drop_hd {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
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

theorem stk_call_hd {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (_hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
theorem give_mem_hd {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_hd {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_hd h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_hd " ident : tactic
macro_rules
  | `(tactic| xdrop_hd $h) => `(tactic| first | exact $h | (have h' := any_absorb_hd $h; xdrop_hd h'))

omit [XHost] in
theorem byte_at_hd {L : List (BitVec 8)} {o : Nat} (h : o < L.length) :
    wordOfBytes .W8 ((L.drop o).take 1) = L[o] := by
  rw [take1_of_lt h, wob8_hd]

omit [XHost] in
theorem plat_hd (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) :
    PlAt base L wi [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] .absent := by
  refine ⟨rfl, fun j h1 h2 => ?_⟩
  have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by lia
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## The region `rz` -/

/-! ## The region `gen` -/

/-! ## The region `rzf` -/

theorem pcells_hd (x : RArgs V cap pre) (B S : BitVec 64) (wi : LImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S x.q.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

omit [XHost] in
theorem xcap_fuel_hd (wi : LImg) (f : BitVec 64) : ({ wi with c := { wi.c with fuel := f } }).xcap = wi.xcap := rfl

/-! ## The region `zero` -/

omit [XHost] in
theorem len12_hd {l : List (BitVec 64)} (h : l.length = 12) :
    ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11, l = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] := by
  match l, h with
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11], _ => exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, rfl⟩

omit [XHost] in
theorem lrec_cells_hd (r l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : BitVec 64) :
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1288#64) ↦₆₄ l1) ∗ ((r + 1296#64) ↦₆₄ l2) ∗ ((r + 1304#64) ↦₆₄ l3) ∗
      ((r + 1312#64) ↦₆₄ l4) ∗ ((r + 1320#64) ↦₆₄ l5) ∗ ((r + 1328#64) ↦₆₄ l6) ∗ ((r + 1336#64) ↦₆₄ l7) ∗
      ((r + 1344#64) ↦₆₄ l8) ∗ ((r + 1352#64) ↦₆₄ l9) ∗ ((r + 1360#64) ↦₆₄ l10) ∗ ((r + 1368#64) ↦₆₄ l11)) =
    (((r + 1280#64) ↦₆₄ l0) ∗ ((r + 1280#64 + 8#64) ↦₆₄ l1) ∗ ((r + 1280#64 + 16#64) ↦₆₄ l2) ∗
      ((r + 1280#64 + 24#64) ↦₆₄ l3) ∗ ((r + 1280#64 + 32#64) ↦₆₄ l4) ∗ ((r + 1280#64 + 40#64) ↦₆₄ l5) ∗
      ((r + 1280#64 + 48#64) ↦₆₄ l6) ∗ ((r + 1280#64 + 56#64) ↦₆₄ l7) ∗ ((r + 1280#64 + 64#64) ↦₆₄ l8) ∗
      ((r + 1280#64 + 72#64) ↦₆₄ l9) ∗ ((r + 1280#64 + 80#64) ↦₆₄ l10) ∗ ((r + 1280#64 + 88#64) ↦₆₄ l11)) := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
theorem xcapZ_hd (wi : LImg) : (wiZ wi).xcap = wi.xcap := rfl

set_option hygiene false in
/-- The memory at an exit of `zero`: the cells `wiZ wi` re-folded into `FMem`. -/
local macro "zmem_hd" : tactic => `(tactic| (
  simp only [FMem, pcells_hd, LCellsC_def, LCells_def]
  simp only [xcapZ_hd]
  simp only [Obj.ObjCells_def, Obj.AreaCells_def, wiZ, lr0, pointsToWords64_cons, pointsToWords64_nil,
    Nat.mul_zero, BitVec.add_zero]
  xnormt
  rw [← h14, ← h15, lrec_cells_hd, hlq]
  xsep hm))

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
