import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplTailDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR2C16TB
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.PgKeys
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLeche.Verify.Scan.Proof.Objects
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## Helpers -/

omit [XHost] in
/-- No LF among the first `c` bytes of a line: 64 bytes past `c` are still in `L` (the reader's margin). -/
theorem room_tmpl {L : List (BitVec 8)} {c : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take c) : c + 64 < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := hL
  have := cur_le_r3 heL hno
  omega

omit [XHost] in
/-- LREC's words of `wiI wi i`. -/
theorem lr_wiI (wi : LImg) (i : Nat) :
    (wiI wi i).lr = [0#64, BitVec.ofNat 64 i, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] := rfl

omit [XHost] in
/-- No LF among the first `N` bytes: none among the first `M ≤ N`. -/
theorem nolf_le_tmpl {L : List (BitVec 8)} {M N : Nat} (h : M ≤ N) (hN : 0x0A#8 ∉ L.take N) :
    0x0A#8 ∉ L.take M := by
  intro hm
  apply hN
  have e : L.take M = (L.take N).take M := by rw [List.take_take, Nat.min_eq_left h]
  rw [e] at hm
  exact List.mem_of_mem_take hm

omit [XHost] in
/-- A byte of a window. -/
theorem win_byte_tmpl {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (hw : Win (bytesU L) o c) (j : Nat)
    {b : BitVec 8} (hj : c[j]? = some (UInt8.ofBitVec b)) : L[o + j]? = some b := by
  unfold Win at hw
  have h1 : ((bytesU L).drop o).take c.length = c := hw
  have hjl : j < c.length := by
    rcases Nat.lt_or_ge j c.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have h2 : (bytesU L)[o + j]? = some (UInt8.ofBitVec b) := by
    rw [← hj, ← h1, List.getElem?_take, if_pos hjl, List.getElem?_drop]
  simp only [bytesU, List.getElem?_map] at h2
  cases hL : L[o + j]? with
  | none => rw [hL] at h2; cases h2
  | some b' =>
    rw [hL] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    have := congrArg UInt8.toBitVec h2
    simp only [UInt8.toBitVec_ofBitVec] at this
    rw [this]

omit [XHost] in
/-- A key of letters `P` (no backslash, no quote) and its closing quote at `a`: con-leche's string reader after
the opening quote. -/
theorem key_lit_tmpl {L : List (BitVec 8)} {a e : Nat} {P : List UInt8} {s : String}
    (hP : ConLeche.Json.strBody (P ++ [34]) = some (P, [])) (hu : ConLeche.Json.unescape P = some s)
    (hw : Win (bytesU L) a (P ++ [34])) (he : a + (P.length + 1) = e) (hle : e ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take e) :
    parseStringRest (line (L.drop a)) = some (s, line (L.drop e)) := by
  subst he
  have hnl' : 0x0A#8 ∉ (L.drop a).take (P.length + 1) := by
    intro hm; apply hnl; rw [List.take_add]; exact List.mem_append_right _ hm
  have e := line_split_pj (L := L.drop a) (k := P.length + 1) (by rw [List.length_drop]; omega) hnl'
  have hb : bytesU ((L.drop a).take (P.length + 1)) = P ++ [34] := by
    unfold Win at hw
    simp only [bytesU, List.map_take, List.map_drop, List.length_append, List.length_singleton] at hw ⊢
    exact hw
  rw [e, hb, List.drop_drop, List.append_assoc, List.singleton_append]
  exact ConLeche.Frontend.parseStringRest_lit hP hu _

omit [XHost] in
/-- A byte that is not whitespace at `a`: `skipWs` leaves the line from `a`. -/
theorem ws_lit_tmpl {L : List (BitVec 8)} {a : Nat} {b : BitVec 8} (hb : L[a]? = some b) (hne : b ≠ 0x0A#8)
    (hws : ConLeche.Json.isWs (UInt8.ofBitVec b) = false) : skipWs (line (L.drop a)) = line (L.drop a) := by
  rw [line_cons_pj hb hne]
  simp [ConLeche.Json.skipWs, hws]

omit [XHost] in
/-- A number at `a`: `skipWs` leaves the line from `a`. -/
theorem ws_num_tmpl {l r : List UInt8} {v : Int} (h : parseNumber l = some (v, r)) : skipWs l = l := by
  obtain ⟨s, hl, hs, -⟩ := ConLeche.Json.parseNumber_sound h
  obtain ⟨c, s', rfl, hc⟩ := numberText_head_pj hs
  subst hl
  have hw : ConLeche.Json.isWs c = false := by
    unfold ConLeche.Json.isWs
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    rcases hc with rfl | ⟨h1, h2⟩
    · decide
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro he <;> subst he <;> revert h1 <;> decide
  simp [ConLeche.Json.skipWs, hw]

omit [XHost] in
theorem nolf_win_tmpl {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : 0x0A#8 ∉ L.take o)
    (hw : Win (bytesU L) o c) (hc : (10 : UInt8) ∉ c) : 0x0A#8 ∉ L.take (o + c.length) := by
  rw [List.take_add]
  intro hm
  rcases List.mem_append.mp hm with h1 | h1
  · exact h h1
  · apply hc
    unfold Win at hw
    rw [← hw]
    have : UInt8.ofBitVec 0x0A#8 ∈ bytesU ((L.drop o).take c.length) := List.mem_map_of_mem h1
    simpa [bytesU, List.map_take, List.map_drop] using this

/-- LREC with its first five words given, the other seven zero. -/
def lrw (w0 w1 w2 w3 w4 : BitVec 64) (wi : LImg) : LImg :=
  { wi with lr := [w0, w1, w2, w3, w4, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] }

omit [XHost] in
/-- A new LREC leaves the scratch buffer's capacity. -/
theorem xcap_with_tmpl (wi : LImg) (lr : List (BitVec 64)) : ({ wi with lr := lr } : LImg).xcap = wi.xcap := rfl

omit [XHost] in
/-- LREC word 1 of `lrw` is the index value. -/
theorem wn1_tmpl (w0 w2 w3 w4 : BitVec 64) (wi : LImg) {i : Nat} (h : i < 2 ^ 64) :
    ConLecheX86.Prove.F1.wn (lrw w0 (BitVec.ofNat 64 i) w2 w3 w4 wi).lr 1 = i := by
  show (BitVec.ofNat 64 i).toNat = i
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

omit [XHost] in
/-- A numeric name's payload: LREC word 0 is 2, word 2 the prefix, word 3 the index. -/
theorem plat_num_tmpl {base : BitVec 64} {L : List (BitVec 8)} {wj : LImg} {w1 wq wk w4 : BitVec 64} {q k : Nat}
    (wi : LImg) (hq : wq = BitVec.ofNat 64 q) (hk : wk = BitVec.ofNat 64 k) (hq64 : q < 2 ^ 64)
    (hk64 : k < 2 ^ 64) : PlAt base L wj (lrw 2#64 w1 wq wk w4 wi).lr (.name (.num q k)) := by
  subst hq hk
  show (2#64 : BitVec 64).toNat = 2 ∧ (BitVec.ofNat 64 q).toNat = q ∧ (BitVec.ofNat 64 k).toNat = k
  refine ⟨rfl, ?_, ?_⟩
  · rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hq64
  · rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk64

set_option hygiene false in
/-- The memory of a head cut whose LREC is `lw`'s list, from the stepped memory `hm` (LREC's words at `rbp`). -/
macro "tmem_tmpl" : tactic => `(tactic| (
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def, lrw, lr_wiI, xcap_with_tmpl];
  rw [← h14];
  simp only [pointsToWords64_cons, pointsToWords64_nil];
  xnormt;
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]))

/-! ## The JSON of the two line forms -/

omit [XHost] in
theorem sb_in_tmpl : ConLeche.Json.strBody ([105, 110] ++ [34]) = some ([105, 110], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_in_tmpl : ConLeche.Json.unescape [105, 110] = some "in" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_num_tmpl : ConLeche.Json.strBody ([110, 117, 109] ++ [34]) = some ([110, 117, 109], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_num_tmpl : ConLeche.Json.unescape [110, 117, 109] = some "num" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_i_tmpl : ConLeche.Json.strBody ([105] ++ [34]) = some ([105], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_i_tmpl : ConLeche.Json.unescape [105] = some "i" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_pre_tmpl : ConLeche.Json.strBody ([112, 114, 101] ++ [34]) = some ([112, 114, 101], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_pre_tmpl : ConLeche.Json.unescape [112, 114, 101] = some "pre" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
