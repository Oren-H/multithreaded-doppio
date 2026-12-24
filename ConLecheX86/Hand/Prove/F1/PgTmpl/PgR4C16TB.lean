import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PgObj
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
/-- The lend of the line, split at an offset. -/
theorem lend_split_r4 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r4 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
theorem any_absorb_r4 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem lineInv_drop_r4 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
    LineInv (L.drop i) := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi : i ≤ eL := by
    rcases Nat.lt_or_ge eL i with h | h
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨eL, by rw [List.getElem?_take, if_pos h, heL]⟩
    · exact h
  refine ⟨⟨eL - i, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show i + (eL - i) = eL by lia, heL]
  · rw [List.length_drop]; lia
  · rw [List.length_drop]; lia

omit [XHost] in
/-- No LF before `i`: `i` is at most the LF's index, so below the length. -/
theorem lt_of_nolf_r4 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
    i < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, _⟩ := h
  rcases Nat.lt_or_ge eL i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨eL, by rw [List.getElem?_take, if_pos h, heL]⟩
  · lia

/-! ## The object's start -/

omit [XHost] in
/-- **`OEnc` at the object's start**: no row seen, LREC's words 2 .. 11 zero. -/
theorem oenc_init_r4 {k : Nat} (hk : IsObjKind k) {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg}
    {lr : List (BitVec 64)} (hz : ∀ j, 2 ≤ j → j < 12 → wd lr j = 0#64) :
    OEnc k base L wi lr (okind k).init 0 true := by
  refine ⟨fun j hj => ⟨fun h => by simp at h, fun _ => ⟨?_, rfl⟩⟩, fun h => absurd h (by decide)⟩
  obtain ⟨-, -, -, -, hw, -⟩ := desc_row_pk hk hj
  unfold rowWords at hw
  unfold RowZero
  by_cases h1 : drowVk k j = 3 ∨ drowVk k j = 4
  · rw [if_pos h1] at hw ⊢
    exact ⟨hz _ (hw _ (by simp)).1 (hw _ (by simp)).2, hz _ (hw _ (by simp)).1 (hw _ (by simp)).2⟩
  · rw [if_neg h1] at hw ⊢
    by_cases h2 : drowVk k j = 6
    · rw [if_pos h2] at hw ⊢
      exact ⟨hz _ (hw _ (by simp)).1 (hw _ (by simp)).2, hz _ (hw _ (by simp)).1 (hw _ (by simp)).2⟩
    · rw [if_neg h2] at hw ⊢
      by_cases h3 : drowVk k j = 7
      · rw [if_pos h3]; trivial
      · rw [if_neg h3] at hw ⊢
        exact hz _ (hw _ (by simp)).1 (hw _ (by simp)).2

/-! ## Bits and lists -/

omit [XHost] in
theorem natList_numJ_r4 (xs : List Nat) : (Json.arr (xs.map NatList.numJ)).natList? = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Json.natList?, List.map_cons, List.mapM_cons] at ih ⊢
    simp only [NatList.numJ, Json.nat?]
    simp [ih]

omit [XHost] in
theorem and_two_pow_r4 (n i : Nat) : n &&& 2 ^ i = if n.testBit i then 2 ^ i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : n.testBit i = true
  · rw [if_pos h, Nat.testBit_two_pow]
    by_cases hk : i = k
    · subst hk; simp [h]
    · simp [hk]
  · rw [if_neg h, Nat.zero_testBit]
    by_cases hk : i = k
    · subst hk; simp [h]
    · simp [hk]

omit [XHost] in
theorem seen_and_r4 {seen j : Nat} (hs : seen < 2 ^ 32) (hj : j < 32) :
    (BitVec.ofNat 32 seen &&& BitVec.ofNat 32 (2 ^ j) = 0#32) ↔ seen.testBit j = false := by
  have h2 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by lia) hj
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h2,
      and_two_pow_r4] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    by_cases hb : seen.testBit j = true
    · rw [if_pos hb] at this; have := Nat.two_pow_pos j; lia
    · simpa using hb
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h2,
      and_two_pow_r4, h]
    simp

omit [XHost] in
theorem seen_or_r4 {seen j : Nat} (hs : seen < 2 ^ 32) (hj : j < 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 seen ||| BitVec.ofNat 32 (2 ^ j)) = BitVec.ofNat 64 (seen ||| 2 ^ j) := by
  have h2 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by lia) hj
  have h3 : seen ||| 2 ^ j < 2 ^ 32 := Nat.or_lt_two_pow hs h2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h2]
  all_goals simp only [Nat.mod_eq_of_lt h3]

omit [XHost] in
theorem kdesc_le_r4 (k : Nat) : kdesc k ≤ 1520 := by
  unfold kdesc
  repeat (first | lia | split)

/-- The frame's 72 bytes at the cut's `rsp` are writable. -/
theorem frame_wr_r4 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : WrOK r 72 := by
  subst hsp
  refine hstk.2.within ?_
  have e : r - (r + 72#64 - BitVec.ofNat 64 (dc + 80)) = BitVec.ofNat 64 (dc + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia

theorem wpS_drow_r4 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {k j : Nat} (h : P ⊢ PgTables.TabImg ∗ F) (ha : PgTables.TabAcc) (hk : IsObjKind k)
    (hj : j < nrows k)
    (c : MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 16#64) .W32
          (BitVec.ofNat 32 (drowBit k j)) →
        MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 20#64) .W32
          (BitVec.ofNat 32 (drowVk k j)) →
        MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 24#64) .W32
          (BitVec.ofNat 32 (drowOff k j)) →
        RdOK (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 16#64) 4 →
        RdOK (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 20#64) 4 →
        RdOK (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 24#64) 4 →
        wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  obtain ⟨-, -, hrow⟩ := desc_rd_pk h hk
  obtain ⟨r1, r2, r3⟩ := hrow j hj
  obtain ⟨-, h1, -, h8, h208⟩ := desc_hdr_pk hk
  have ht := (tab_rdok_pk ha).2
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at c
  rw [show kdesc k + 16 + 32 * j + 16 = kdesc k + 32 * j + 32 by lia,
    show kdesc k + 16 + 32 * j + 20 = kdesc k + 32 * j + 36 by lia,
    show kdesc k + 16 + 32 * j + 24 = kdesc k + 32 * j + 40 by lia] at c
  exact c r1 r2 r3 (ht _ (by lia)) (ht _ (by lia)) (ht _ (by lia))

omit [XHost] in
theorem give_mem_r4 {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- Everything in front of the frame `R` dropped into `anyHeap`. -/
macro "r4_drop " h:ident : tactic =>
  `(tactic| (simp only [sepConj_assoc] at $h:ident; replace $h:ident := give_mem_r4 $h:ident; repeat (first | with_reducible exact $h:ident | replace $h:ident := any_absorb_r4 $h:ident)))

omit [XHost] in
/-- The lend of the line's rest at `i`, split at `i + n`. -/
theorem lend_drop_split_r4 (a : BitVec 64) (L : List (BitVec 8)) {i n : Nat} (h : i + n ≤ L.length) :
    ((a + BitVec.ofNat 64 i) ↦ᵣ L.drop i) =
      ((a + BitVec.ofNat 64 i) ↦ᵣ (L.drop i).take n) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ᵣ L.drop (i + n)) := by
  rw [lend_split_r4 (a + BitVec.ofNat 64 i) (L.drop i) (j := n) (by rw [List.length_drop]; lia),
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, List.drop_drop]

/-- A load from a read-only lend. -/
theorem wpS_rd_r4 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

omit [XHost] in
theorem getD_drop_r4 {L : List (BitVec 8)} {i e : Nat} {b : BitVec 8} (hl : i + e < L.length)
    (h : (L.drop i).getD e 0#8 = b) : L[i + e]? = some b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem hl, Option.getD_some] at h
  rw [List.getElem?_eq_getElem hl, h]

omit [XHost] in
theorem sw_off_r4 (k j : Nat) : BitVec.setWidth 64 (BitVec.ofNat 32 (drowOff k j)) = BitVec.ofNat 64 (drowOff k j) := by
  have h : drowOff k j < 2 ^ 32 := by unfold drowOff; exact Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-! ## The list of value kind 7 -/

theorem wpS_ex_r4 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ a, wpS p Q E s (Satisfies (P a))) :
    wpS p Q E s (Satisfies (∃∗ a, P a)) := by
  intro m hm
  obtain ⟨hh, ⟨a, hP⟩, hk⟩ := hm
  exact h a m ⟨hh, hP, hk⟩

omit [XHost] in
theorem sat_ex_r4 {α : Type} {P : α → SepProp} {m : Mem 64} (a : α) (h : m ⊨ P a) : m ⊨ ∃∗ a, P a := by
  obtain ⟨hh, hP, hk⟩ := h
  exact ⟨hh, ⟨a, hP⟩, hk⟩

omit [XHost] in
theorem mr16_r4 (r : BitVec 64) :
    memRegion r 16 = ∃∗ v : BitVec 64, ∃∗ w : BitVec 64, (r ↦₆₄ v) ∗ ((r + 8#64) ↦₆₄ w) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split r 8 8 (by decide), memRegion_eight, memRegion_eight,
    sepExists_sepConj]
  simp only [sepConj_sepExists]

omit [XHost] in
theorem put_length_r4 (LW : List (BitVec 64)) (top : Nat) (xs : List Nat) (h : top + xs.length ≤ LW.length) :
    (NatList.put LW top xs).length = LW.length := by
  show (LW.take top ++ xs.map (BitVec.ofNat 64) ++ LW.drop (top + xs.length)).length = _
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
  lia

omit [XHost] in
theorem arr_step_r4 {L : List (BitVec 8)} {a n : Nat} {v : Json} (ha : a ≤ L.length)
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

theorem stk_slot_r4 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : WrOK r 16 := by
  subst hsp
  have e : r = r + 72#64 - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 (dc + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; exact hstk.2.sub (dc + 8) 16 (by lia)

theorem rd_drop_r4 {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by lia)

def vimg_r4 (wi : LImg) (f : BitVec 64) (W' : List (BitVec 64)) : LImg :=
  { wi with c := { wi.c with fuel := f, LA := { wi.c.LA with W := W' } } }

omit [XHost] in
theorem xcap_v_r4 (wi : LImg) (f : BitVec 64) (W' : List (BitVec 64)) : (vimg_r4 wi f W').xcap = wi.xcap := rfl

omit [XHost] in
theorem vk_ne_r4 {v c : Nat} (h : (BitVec.ofNat 32 v == BitVec.ofNat 32 c) = false) : v ≠ c := by
  intro e; subst e; simp at h

/-! ## Region `obj` -/

/-! ## Region `omem` -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
