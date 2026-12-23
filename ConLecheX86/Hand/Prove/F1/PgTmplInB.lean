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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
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

/-- The lend of the line from `i`, split at `j`. -/
theorem lend_split2_tmpl (a : BitVec 64) (L : List (BitVec 8)) {i j : Nat} (hij : i ≤ j) (hj : j ≤ L.length) :
    ((a + BitVec.ofNat 64 i) ↦ᵣ L.drop i) =
      ((a + BitVec.ofNat 64 i) ↦ᵣ (L.drop i).take (j - i)) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  rw [lend_split_r3 (a + BitVec.ofNat 64 i) (L.drop i) (j := j - i) (by rw [List.length_drop]; omega),
    addr_add_r3, List.drop_drop, show i + (j - i) = j by omega]

omit [XHost] in
theorem addr3_tmpl (b : BitVec 64) {x y c z : Nat} (h : x + y + c = z) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 z := by
  rw [addr_add_r3, addr_add_r3, ← h, Nat.add_assoc]

omit [XHost] in
/-- A window of the bytes from `a`: a window of the line at `a + o`. -/
theorem win_drop_tmpl {L : List (BitVec 8)} {a o : Nat} {c : List UInt8} (h : Win (bytesU (L.drop a)) o c) :
    Win (bytesU L) (a + o) c := by
  unfold Win at *
  simpa [bytesU, List.map_drop, List.drop_drop] using h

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

/-- **The line `{"in":I,"num":{"i":K,"pre":P}}`**, read from the windows of its fixed bytes and the three numbers'
values: con-leche's object after its last `}` at `c + 1`. -/
theorem tnum_json_tmpl {L : List (BitVec 8)} {I K P a b c : Nat} (hL : LineAt L)
    (h0 : Win (bytesU L) 0 [123, 34, 105, 110, 34, 58]) (ha6 : 6 < a)
    (hI : parseValue (line (L.drop 6)) = some (.num (I : Int), line (L.drop a)))
    (hIs : skipWs (line (L.drop 6)) = line (L.drop 6))
    (h1 : Win (bytesU L) a [44, 34, 110, 117, 109, 34, 58, 123])
    (h2 : Win (bytesU L) (a + 8) [34, 105, 34, 58]) (hab : a + 12 < b)
    (hK : parseValue (line (L.drop (a + 12))) = some (.num (K : Int), line (L.drop b)))
    (hKs : skipWs (line (L.drop (a + 12))) = line (L.drop (a + 12)))
    (h3 : Win (bytesU L) b [44, 34, 112, 114, 101, 34, 58]) (hbc : b + 7 < c)
    (hP : parseValue (line (L.drop (b + 7))) = some (.num (P : Int), line (L.drop c)))
    (hPs : skipWs (line (L.drop (b + 7))) = line (L.drop (b + 7)))
    (h4 : Win (bytesU L) c [125, 125]) (hnl : 0x0A#8 ∉ L.take c) :
    LContA L [("in", .num (I : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])] (c + 1) ∧
      0x0A#8 ∉ L.take (c + 2) ∧ c + 2 < L.length ∧ skipWs (line (L.drop (c + 1))) = line (L.drop (c + 1)) := by
  have hc0 : L[c + 0]? = some 0x7D#8 := win_byte_tmpl h4 0 (b := 0x7D#8) rfl
  have hc1 : L[c + 1]? = some 0x7D#8 := win_byte_tmpl h4 1 (b := 0x7D#8) rfl
  rw [Nat.add_zero] at hc0
  have hn1 : 0x0A#8 ∉ L.take (c + 1) := nolf_succ_pj hnl hc0 (by decide)
  have hn2 : 0x0A#8 ∉ L.take (c + 2) := nolf_succ_pj hn1 hc1 (by decide)
  have hlen : c + 2 < L.length := lt_of_nolf_r3 hL hn2
  have nl : ∀ j, j ≤ c → 0x0A#8 ∉ L.take j := fun j hj => nolf_le_tmpl hj hnl
  have b0 : L[0 + 0]? = some 0x7B#8 := win_byte_tmpl h0 0 (b := 0x7B#8) rfl
  have b1 : L[0 + 1]? = some 0x22#8 := win_byte_tmpl h0 1 (b := 0x22#8) rfl
  have b5 : L[0 + 5]? = some 0x3A#8 := win_byte_tmpl h0 5 (b := 0x3A#8) rfl
  simp only [Nat.zero_add] at b0 b1 b5
  have w0 : skipWs (line (L.drop 0)) = line (L.drop 0) := ws_lit_tmpl b0 (by decide) rfl
  rw [List.drop_zero] at w0
  have w1 : skipWs (line (L.drop 1)) = line (L.drop 1) := ws_lit_tmpl b1 (by decide) rfl
  have w5 : skipWs (line (L.drop 5)) = line (L.drop 5) := ws_lit_tmpl b5 (by decide) rfl
  have k0 : parseStringRest (line (L.drop (1 + 1))) = some ("in", line (L.drop 5)) :=
    key_lit_tmpl sb_in_tmpl ue_in_tmpl (win_sub h0 2 ([105, 110] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 5 (by omega))
  have s0 : LCont L [] 1 := lcont_open_pj (c0 := 0) (by rw [List.drop_zero]; exact w0) b0 w1 (by omega) (nl 1 (by omega))
  obtain ⟨m0, -⟩ := lmem_key_pj (k := "in") (c := 1) (e := 5) (c2 := 5) (cv := 6) s0 k0 b1 w5 b5 hIs (by omega)
    (nl 6 (by omega)) (by omega)
  have s1 := m0 (.num (I : Int)) a (by omega) (by omega) (nl a (by omega)) hI
  have ba : L[a + 0]? = some 0x2C#8 := win_byte_tmpl h1 0 (b := 0x2C#8) rfl
  have ba1 : L[a + 1]? = some 0x22#8 := win_byte_tmpl h1 1 (b := 0x22#8) rfl
  have ba6 : L[a + 6]? = some 0x3A#8 := win_byte_tmpl h1 6 (b := 0x3A#8) rfl
  have ba7 : L[a + 7]? = some 0x7B#8 := win_byte_tmpl h1 7 (b := 0x7B#8) rfl
  rw [Nat.add_zero] at ba
  have s2 := lconta_comma_pj s1 (ws_lit_tmpl ba (by decide) rfl) ba (ws_lit_tmpl ba1 (by decide) rfl) (by omega)
    (nl (a + 1) (by omega))
  have k1 : parseStringRest (line (L.drop (a + 1 + 1))) = some ("num", line (L.drop (a + 6))) :=
    key_lit_tmpl sb_num_tmpl ue_num_tmpl (win_sub h1 2 ([110, 117, 109] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 6) (by omega))
  obtain ⟨m1, -⟩ := lmem_key_pj (k := "num") (c := a + 1) (e := a + 6) (c2 := a + 6) (cv := a + 7) s2 k1 ba1
    (ws_lit_tmpl ba6 (by decide) rfl) ba6 (ws_lit_tmpl ba7 (by decide) rfl) (by omega) (nl (a + 7) (by omega))
    (by omega)
  have bi0 : L[a + 8 + 0]? = some 0x22#8 := win_byte_tmpl h2 0 (b := 0x22#8) rfl
  have bi3 : L[a + 8 + 3]? = some 0x3A#8 := win_byte_tmpl h2 3 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bi0
  have o0 : OCont L (a + 7) [] (a + 8) := ocont_open_pj ba7 (ws_lit_tmpl bi0 (by decide) rfl)
  have k2 : parseStringRest (line (L.drop (a + 8 + 1))) = some ("i", line (L.drop (a + 8 + 3))) :=
    key_lit_tmpl sb_i_tmpl ue_i_tmpl (win_sub h2 1 ([105] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 8 + 3) (by omega))
  obtain ⟨om0, -⟩ := omem_key_pj (k := "i") (c := a + 8) (e := a + 8 + 3) (c2 := a + 8 + 3) (cv := a + 12) o0 k2
    bi0 (ws_lit_tmpl bi3 (by decide) rfl) bi3 hKs (by omega) (nl (a + 12) (by omega)) (by omega)
  have o1 := om0 (.num (K : Int)) b (by omega) (by omega) (nl b (by omega)) hK
  have bb : L[b + 0]? = some 0x2C#8 := win_byte_tmpl h3 0 (b := 0x2C#8) rfl
  have bb1 : L[b + 1]? = some 0x22#8 := win_byte_tmpl h3 1 (b := 0x22#8) rfl
  have bb6 : L[b + 6]? = some 0x3A#8 := win_byte_tmpl h3 6 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bb
  have o2 := oconta_comma_pj o1 (ws_lit_tmpl bb (by decide) rfl) bb (ws_lit_tmpl bb1 (by decide) rfl) (by omega)
    (nl (b + 1) (by omega))
  have k3 : parseStringRest (line (L.drop (b + 1 + 1))) = some ("pre", line (L.drop (b + 6))) :=
    key_lit_tmpl sb_pre_tmpl ue_pre_tmpl (win_sub h3 2 ([112, 114, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (b + 6) (by omega))
  obtain ⟨om1, -⟩ := omem_key_pj (k := "pre") (c := b + 1) (e := b + 6) (c2 := b + 6) (cv := b + 7) o2 k3 bb1
    (ws_lit_tmpl bb6 (by decide) rfl) bb6 hPs (by omega) (nl (b + 7) (by omega)) (by omega)
  have o3 := om1 (.num (P : Int)) c (by omega) (by omega) hnl hP
  have pv := oconta_close_pj o3 (ws_lit_tmpl hc0 (by decide) rfl) hc0 hn1
  have s3 := m1 _ (c + 1) (by omega) (by omega) hn1 pv
  refine ⟨?_, hn2, hlen, ws_lit_tmpl hc1 (by decide) rfl⟩
  simpa using s3

omit [XHost] in
/-- The line `{"in":I,"num":{"i":K,"pre":P}}` decodes to the name `num P K` at index `I`. -/
theorem tnum_dec_tmpl (I K P : Nat) :
    decodeLineMembers [("in", .num (I : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])]
      none .absent = .ok (some (.in, I), .name (.num P K)) := by
  have e1 : Key.ofString "in" = .kIn := by decide +kernel
  have e2 : Key.ofString "num" = .kNum := by decide +kernel
  have e3 : Key.ofString "i" = .kI := by decide +kernel
  have e4 : Key.ofString "pre" = .kPre := by decide +kernel
  have h3 : ((3 : UInt32) &&& 3) = 3 := by decide
  simp [decodeLineMembers, decodeLineMember, e1, e2, decodeNumName, decodeObject, decodeMembers, numNameFields,
    e3, e4, Json.nat?, LinePayload.isAbsent, Field.of]
  simp only [bind, Except.bind]
  rw [if_pos h3]

set_option maxHeartbeats 4000000 in
theorem r_tnum {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T)
    (hcall : CallH V cap pre dc x R ra t (AcPre3 V cap pre dc x t 2) cNNum T) (wi : LImg) (w16 w24 : BitVec 64)
    (i n : Nat) :
    (zcuts V cap pre room dc x R ra t).Region (fun st => Runs st.pc st.data T) (.tnum wi w16 w24 i n) := by
  xenter hk
  obtain ⟨⟨hfr, hzi, hfirst, hbx, h12, h13, hbp⟩, hwin, hdx, hi19, hnL, hnnl, hpn⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hzi' := hzi
  obtain ⟨hpok, hpacc, hkeep⟩ := hzi'
  have hlok : LOKc cap x.p (wiI wi i) := hpok.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiI wi i) := hpacc.2.2.2.2
  have hroom : 6 + n + 64 < x.L.length := room_tmpl hlineat hnnl
  have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
    rw [h14]; exact hlacc.1.sub 1280 96 (by omega)
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp]; exact hwS
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub (6 + n) 8 (by omega)
  have hrd1 : RdOK (s.regs.rdx.toBitVec + 8#64) 4 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (6 + n + 8) 4 (by omega)
  have hrd2 : RdOK (s.regs.rdx.toBitVec + 12#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (6 + n + 12) 1 (by omega)
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def]
  rw [lr_wiI, ← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n) .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 8) .W32 (addr := s.regs.rdx.toBitVec + 8#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (6 + n + 12) .W8 (addr := s.regs.rdx.toBitVec + 12#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rz (wiI wi i) w16 w24)
    · exact ⟨hfr, hzi, hfirst, hbx, h12⟩
    · tmem_tmpl
      xsep hm
  · xcut (.rz (wiI wi i) w16 w24)
    · exact ⟨hfr, hzi, hfirst, hbx, h12⟩
    · tmem_tmpl
      xsep hm
  · xcut (.rz (wiI wi i) w16 w24)
    · exact ⟨hfr, hzi, hfirst, hbx, h12⟩
    · tmem_tmpl
      xsep hm
  rename_i hc0 hc1 hc2
  have hw1 : Win (bytesU x.L) (6 + n) [44, 34, 110, 117, 109, 34, 58, 123] :=
    win_cmp (w := .W64) (o := 6 + n) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have hw2 : Win (bytesU x.L) (6 + n + 8) [34, 105, 34, 58] :=
    win_cmp (w := .W32) (o := 6 + n + 8) (n := 4) (by omega) rfl rfl hc1 (by decide)
  have hnl8 : 0x0A#8 ∉ x.L.take (6 + n + 8) := nolf_win_tmpl hnnl hw1 (by decide)
  have hnl12 : 0x0A#8 ∉ x.L.take (6 + n + 12) := nolf_win_tmpl hnl8 hw2 (by decide)
  rw [lend_split_r3 x.base x.L (j := 6 + n + 12) (by omega)]
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (6 + n + 12), x.L.drop (6 + n + 12)⟩ : LineArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hlineat hnl12⟩
    show s.regs.rdx.toBitVec + 12#64 = _
    rw [hdx, addr_add_r3]
  case hacc => exact rd_drop_r3 hrL (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept) (by xdrop_r3 hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hnr, hrsi, hrdi, -, -, -, -⟩ := hres
    simp only [PsNat.psNatC]
    have hnr' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (6 + n + 12), x.L.drop (6 + n + 12)⟩ s1.regs.rax.toBitVec
      s1.regs.rdx.toBitVec := hnr
    have hKs : skipWs (line (x.L.drop (6 + n + 12))) = line (x.L.drop (6 + n + 12)) := by
      obtain ⟨_, _, _, _, _, _, _, hp⟩ := hnr'
      exact ws_num_tmpl hp
    obtain ⟨n2, K, hdx2, hax2, hK19, hn2, hn2L, hn2nl, hpvK⟩ := nat_step_pj (by omega) hnl12 hnr'
    have hroom2 : 6 + n + 12 + n2 + 64 < x.L.length := room_tmpl hlineat hn2nl
    have hrd3 : RdOK s1.regs.rdx.toBitVec 4 := by
      rw [hdx2, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2) 4 (by omega)
    have hrd4 : RdOK (s1.regs.rdx.toBitVec + 3#64) 4 := by
      rw [hdx2, addr_add_r3, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2 + 3) 4 (by omega)
    have hrd5 : RdOK (s1.regs.rdx.toBitVec + 7#64) 1 := by
      rw [hdx2, addr_add_r3, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2 + 7) 1 (by omega)
    xstep 1
    refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 (6 + n + 12)) (L := x.L.drop (6 + n + 12)) n2 .W32
      (addr := s1.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx2
      (fun r3 => ?_)
    refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 (6 + n + 12)) (L := x.L.drop (6 + n + 12)) (n2 + 3) .W32
      (addr := s1.regs.rdx.toBitVec + 3#64) (by xent) (by simp only [Width.bytes, List.length_drop]; omega)
      (by rw [hdx2, addr_add_r3]) (fun r4 => ?_)
    refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 (6 + n + 12)) (L := x.L.drop (6 + n + 12)) (n2 + 7) .W8
      (addr := s1.regs.rdx.toBitVec + 7#64) (by xent) (by simp only [Width.bytes, List.length_drop]; omega)
      (by rw [hdx2, addr_add_r3]) (fun r5 => ?_)
    xrun hk stops ["pg_line__end"]
    · xcut (.rz (lrw 0#64 (BitVec.ofNat 64 i) 0#64 s1.regs.rax.toBitVec 0#64 (wiI wi i)) w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
          ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hkeep⟩, hfirst, hbx, h12⟩
      · tmem_tmpl
        rw [lend_split_r3 x.base x.L (j := 6 + n + 12) (by omega)]
        xsep hm
    · xcut (.rz (lrw 0#64 (BitVec.ofNat 64 i) 0#64 s1.regs.rax.toBitVec 0#64 (wiI wi i)) w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
          ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hkeep⟩, hfirst, hbx, h12⟩
      · tmem_tmpl
        rw [lend_split_r3 x.base x.L (j := 6 + n + 12) (by omega)]
        xsep hm
    · xcut (.rz (lrw 0#64 (BitVec.ofNat 64 i) 0#64 s1.regs.rax.toBitVec 0#64 (wiI wi i)) w16 w24)
      · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
          ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hkeep⟩, hfirst, hbx, h12⟩
      · tmem_tmpl
        rw [lend_split_r3 x.base x.L (j := 6 + n + 12) (by omega)]
        xsep hm
    rename_i hc3 hc4 hc5
    have w3a : Win (bytesU x.L) (6 + n + 12 + n2) [44, 34, 112, 114] :=
      win_drop_tmpl (win_cmp (L := x.L.drop (6 + n + 12)) (w := .W32) (o := n2) (n := 4)
        (by simp only [List.length_drop]; omega) rfl rfl hc3 (by decide))
    have w3b : Win (bytesU x.L) (6 + n + 12 + (n2 + 3)) [114, 101, 34, 58] :=
      win_drop_tmpl (win_cmp (L := x.L.drop (6 + n + 12)) (w := .W32) (o := n2 + 3) (n := 4)
        (by simp only [List.length_drop]; omega) rfl rfl hc4 (by decide))
    have w3 : Win (bytesU x.L) (6 + n + 12 + n2) [44, 34, 112, 114, 101, 34, 58] :=
      win_app (c := [44, 34, 112, 114]) (d := [101, 34, 58]) w3a (win_sub w3b 1 [101, 34, 58] (by decide) (by decide))
    have hnl19 : 0x0A#8 ∉ x.L.take (6 + n + 12 + n2 + 7) := nolf_win_tmpl hn2nl w3 (by decide)
    rw [lend_split2_tmpl x.base x.L (i := 6 + n + 12) (j := 6 + n + 12 + n2 + 7) (by omega) (by omega)]
    xcallHe hnat with (⟨x.base + BitVec.ofNat 64 (6 + n + 12 + n2 + 7), x.L.drop (6 + n + 12 + n2 + 7)⟩ : LineArgs)
      (frame := F2)
    case hd => omega
    case hmem =>
      simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r3 hlineat hnl19⟩
      show s1.regs.rdx.toBitVec + 7#64 = _
      rw [hdx2]; exact addr3_tmpl _ (by omega)
    case hacc => exact rd_drop_r3 hrL (by omega)
    case hstk => exact stk_call_r3 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
        (by xdrop_r3 hm')))
    case hret =>
      intro s2 hres2
      obtain ⟨hnr2, -, -, -, -, -, -⟩ := hres2
      simp only [PsNat.psNatC]
      have hnr2' : PsNat.NatRes ⟨x.base + BitVec.ofNat 64 (6 + n + 12 + n2 + 7), x.L.drop (6 + n + 12 + n2 + 7)⟩
        s2.regs.rax.toBitVec s2.regs.rdx.toBitVec := hnr2
      have hPs : skipWs (line (x.L.drop (6 + n + 12 + n2 + 7))) = line (x.L.drop (6 + n + 12 + n2 + 7)) := by
        obtain ⟨_, _, _, _, _, _, _, hp⟩ := hnr2'
        exact ws_num_tmpl hp
      obtain ⟨n3, P, hdx3, hax3, hP19, hn3, hn3L, hn3nl, hpvP⟩ := nat_step_pj (by omega) hnl19 hnr2'
      have hroom3 : 6 + n + 12 + n2 + 7 + n3 + 64 < x.L.length := room_tmpl hlineat hn3nl
      have hrd6 : RdOK s2.regs.rdx.toBitVec 2 := by
        rw [hdx3, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2 + 7 + n3) 2 (by omega)
      xstep 1
      refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 (6 + n + 12 + n2 + 7)) (L := x.L.drop (6 + n + 12 + n2 + 7))
        n3 .W16 (addr := s2.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx3
        (fun r6 => ?_)
      xrun hk stops ["pg_line__end"]
      · xcut (.rz (lrw 0#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i)) w16 w24)
        · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
            ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, hkeep⟩, hfirst, hbx, h12⟩
        · tmem_tmpl
          rw [lend_split_r3 x.base x.L (j := 6 + n + 12) (by omega),
            lend_split2_tmpl x.base x.L (i := 6 + n + 12) (j := 6 + n + 12 + n2 + 7) (by omega) (by omega),
            show 6 + n + 12 + n2 + 7 - (6 + n + 12) = n2 + 7 by omega]
          rw [show 6 + n + 12 + n2 - (6 + n + 5) = n2 + 7 by omega] at hm
          xsep hm
      · rename_i hc6 _
        have hn0 : 0 < n := by
          have := (parseValue_of_number_pj hpn).2
          simp only [List.length_drop] at this
          omega
        have hdrop : (x.L.drop 6).drop n = x.L.drop (6 + n) := by rw [List.drop_drop, Nat.add_comm]
        have hI : parseValue (line (x.L.drop 6)) = some (.num (i : Int), line (x.L.drop (6 + n))) := by
          rw [(parseValue_of_number_pj hpn).1, line_drop_eq_pj (by simp only [List.length_drop]; omega)
            (fun h => hnnl (by rw [List.take_add]; exact List.mem_append_right _ h)), hdrop]
        have h4 : Win (bytesU x.L) (6 + n + 12 + n2 + 7 + n3) [125, 125] :=
          win_drop_tmpl (win_cmp (L := x.L.drop (6 + n + 12 + n2 + 7)) (w := .W16) (o := n3) (n := 2)
            (by simp only [List.length_drop]; omega) rfl rfl hc6 (by decide))
        obtain ⟨hLC, hnlc, hlenc, hskc⟩ := tnum_json_tmpl (I := i) (K := K) (P := P) (a := 6 + n)
          (b := 6 + n + 12 + n2) (c := 6 + n + 12 + n2 + 7 + n3) hlineat hwin (by omega) hI (ws_num_tmpl hpn)
          hw1 hw2 (by omega) hpvK hKs w3 (by omega) hpvP hPs h4 hn3nl
        have hi64 : i < 2 ^ 64 := Nat.lt_trans hi19 (by decide)
        have hb7 : x.L[6 + n + 12 + n2 + 7 + n3 + 1]? = some 0x7D#8 := win_byte_tmpl h4 1 rfl
        have hrdlf : RdOK (s2.regs.rdx.toBitVec + 2#64) 1 := by
          rw [hdx3, addr_add_r3, addr_add_r3]; exact hrL.sub (6 + n + 12 + n2 + 7 + n3 + 2) 1 (by omega)
        refine wpS_rd_r3 (a := x.base + BitVec.ofNat 64 (6 + n + 12 + n2 + 7)) (L := x.L.drop (6 + n + 12 + n2 + 7))
          (n3 + 2) .W8 (addr := s2.regs.rdx.toBitVec + 2#64) (by xent)
          (by simp only [Width.bytes, List.length_drop]; omega) (by rw [hdx3]; exact addr_add_r3 _ n3 2)
          (fun r7 => ?_)
        xrun hk stops ["pg_line__end"]
        · refine exit_end fun m hm' => hlend ⟨6 + n + 12 + n2 + 7 + n3 + 1,
              [("in", .num (i : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])],
              some (.in, i), .name (.num P K),
              lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i), w16, w24⟩
            (6 + n + 12 + n2 + 7 + n3 + 1) _
            ⟨⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
              ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, tnum_dec_tmpl i K P,
                ⟨fun _ _ => wn1_tmpl _ _ _ _ _ hi64, fun h => absurd h (by simp)⟩,
                (show 6 + n + 12 + n2 + 7 + n3 + 1 < x.L.length by omega),
                (show 0x0A#8 ∉ x.L.take (6 + n + 12 + n2 + 7 + n3 + 1) from nolf_le_tmpl (by omega) hnlc), hkeep⟩,
              plat_num_tmpl _ hax3 hax2 (Nat.lt_trans hP19 (by decide)) (Nat.lt_trans hK19 (by decide)), ?_⟩,
              hLC, hskc, Nat.le_refl _, (by omega), nolf_le_tmpl (by omega) hnlc, ?_⟩ ?_
          · show _ = BitVec.ofNat 64 (idxCode _ + 256 * x.fl)
            simp only [idxCode, h12, hfirst] <;> decide
          · show s2.regs.rdx.toBitVec + 1#64 = _
            rw [hdx3]; exact addr3_tmpl _ (by omega)
          · tmem_tmpl
            rw [lend_split_r3 x.base x.L (j := 6 + n + 12) (by omega),
              lend_split2_tmpl x.base x.L (i := 6 + n + 12) (j := 6 + n + 12 + n2 + 7) (by omega) (by omega),
              show 6 + n + 12 + n2 + 7 - (6 + n + 12) = n2 + 7 by omega]
            rw [show 6 + n + 12 + n2 - (6 + n + 5) = n2 + 7 by omega] at hm'
            xsep hm'
        ·
          rename_i hlf0
          have hstk' := hstk
          obtain ⟨hsr, hsw⟩ := hstk'
          rw [hsp] at hsr hsw
          xrun hk stops ["pg_line__end"]
          have hlf : x.L[6 + n + 12 + n2 + 7 + n3 + 1 + 1]'(by omega) = 0x0A#8 :=
            lf_of_cmp (a := 6 + n + 12 + n2 + 7) (o := n3 + 2) (by omega) (by omega) hlf0
          have hdone := done_tail V cap pre (x := x)
            (g := ⟨6 + n + 12 + n2 + 7 + n3 + 1, [("in", .num (i : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])], some (.in, i), .name (.num P K), lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i), w16, w24⟩)
            (c1 := 6 + n + 12 + n2 + 7 + n3 + 1) hLC hskc hb7 (nolf_le_tmpl (by omega) hnlc) (by omega) hlf (tnum_dec_tmpl i K P)
            (show (2 : Nat) ≠ 0 by decide) (show (1 : Nat) = clsOf 2 by decide)
            (s16 := s2.regs.rdx.toBitVec + 3#64) (by rw [hdx3]; exact addr3_tmpl _ (by omega))
          refine wpS_mono (fun _ h => h) (fun a s' h => Runs.done (Or.inl h)) ?_
          refine wpS_conseq (M' := Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x (lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i)))
            (s2.regs.rdx.toBitVec + 3#64) w24 s.regs.rsp.toBitVec)) (fun m hm => ?_) ?_
          · tmem_tmpl
            rw [lend_split_r3 x.base x.L (j := 6 + n + 12) (by omega),
              lend_split2_tmpl x.base x.L (i := 6 + n + 12) (j := 6 + n + 12 + n2 + 7) (by omega) (by omega),
              show 6 + n + 12 + n2 + 7 - (6 + n + 12) = n2 + 7 by omega]
            rw [show 6 + n + 12 + n2 - (6 + n + 5) = n2 + 7 by omega] at hm
            xsep hm
          · refine hcall ⟨6 + n + 12 + n2 + 7 + n3 + 1, [("in", .num (i : Int)), ("num", .obj [("i", .num (K : Int)), ("pre", .num (P : Int))])], some (.in, i), .name (.num P K), lrw 2#64 (BitVec.ofNat 64 i) s2.regs.rax.toBitVec s1.regs.rax.toBitVec 0#64 (wiI wi i),
                s2.regs.rdx.toBitVec + 3#64, w24⟩ _ _
              ⟨⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩,
                ⟨pok_lr_r3 hpok rfl, pacc_lr_r3 hpacc, tnum_dec_tmpl i K P,
                  ⟨fun _ _ => wn1_tmpl _ _ _ _ _ hi64, fun h => absurd h (by simp)⟩,
                  (show 6 + n + 12 + n2 + 7 + n3 + 1 < x.L.length by omega),
                  (show 0x0A#8 ∉ x.L.take (6 + n + 12 + n2 + 7 + n3 + 1) from nolf_le_tmpl (by omega) hnlc), hkeep⟩,
                plat_num_tmpl _ hax3 hax2 (Nat.lt_trans hP19 (by decide)) (Nat.lt_trans hK19 (by decide)), ?r12⟩,
              hdone, rfl, by decide, hfirst, rfl, rfl, rfl⟩
            case r12 =>
              show _ = BitVec.ofNat 64 (idxCode _ + 256 * x.fl)
              simp only [idxCode, h12, hfirst] <;> decide

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
