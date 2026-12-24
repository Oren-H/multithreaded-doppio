import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLeche.Verify.Scan.Proof.JsonParseCorrect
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
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## Windows of the line and con-leche's reader on them -/

omit [XHost] in
/-- A window ends inside the line. -/
theorem win_len_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (hc : 0 < c.length) :
    o + c.length ≤ L.length := by
  have := congrArg List.length h
  simp only [List.length_take, List.length_drop] at this
  rw [ConLecheX86.Prove.F1.bytesU_length] at this
  omega

omit [XHost] in
/-- A window without LF is the start of the line from its offset. -/
theorem line_win_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (h10 : 10 ∉ c) :
    line (L.drop o) = c ++ line (L.drop (o + c.length)) := by
  have hb : ∀ n, bytesU (L.drop n) = (bytesU L).drop n := fun n => by simp [bytesU, List.map_drop]
  have e : (bytesU L).drop o = c ++ (bytesU L).drop (o + c.length) := by
    have := List.take_append_drop c.length ((bytesU L).drop o)
    rw [h, List.drop_drop] at this
    exact this.symm
  unfold line
  rw [hb, hb, e, List.takeWhile_append_of_pos]
  intro a ha
  have : a ≠ 10 := fun e => h10 (e ▸ ha)
  simpa using this

/-- A window without LF, from its `i`-th byte on. -/
theorem line_win_at_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (h10 : 10 ∉ c)
    (i : Nat) (hi : i ≤ c.length) : line (L.drop (o + i)) = c.drop i ++ line (L.drop (o + c.length)) := by
  have w := win_sub h i (c.drop i) (by rw [List.take_of_length_le (Nat.le_refl _)]) (by simp; omega)
  have h10' : 10 ∉ c.drop i := fun hm => h10 (List.mem_of_mem_drop hm)
  rw [line_win_tie w h10']
  congr 3
  simp; omega

omit [XHost] in
/-- A byte of a window. -/
theorem win_get_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (i : Nat)
    {b : BitVec 8} (hc : c[i]? = some (UInt8.ofBitVec b)) : L[o + i]? = some b := by
  have hi : i < c.length := by
    rcases Nat.lt_or_ge i c.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hc; cases hc
  have e := congrArg (·[i]?) h
  simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop] at e
  rw [hc] at e
  rcases hL : L[o + i]? with _ | b'
  · simp [bytesU, hL] at e
  · simp only [bytesU, List.getElem?_map, hL, Option.map_some, Option.some.injEq] at e
    have := congrArg UInt8.toBitVec e
    simp only [UInt8.toBitVec_ofBitVec] at this
    rw [this]

omit [XHost] in
/-- No LF up to the end of a window without LF. -/
theorem nolf_win_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (h10 : 10 ∉ c)
    (hno : 0x0A#8 ∉ L.take o) : 0x0A#8 ∉ L.take (o + c.length) := by
  apply nolf_add_pj hno
  intro hm
  apply h10
  have e : bytesU ((L.drop o).take c.length) = c := by
    have := h
    unfold Win at this
    simpa [bytesU, List.map_take, List.map_drop] using this
  rw [← e]
  exact List.mem_map_of_mem hm

omit [XHost] in
/-- A key of plain characters, read by con-leche's string reader after its quote. -/
theorem psr_key_tie (k : String) (kb : List UInt8) (hb : k.toList.flatMap String.utf8EncodeChar = kb)
    (hp : ∀ c ∈ k.toList, ConLeche.Json.PlainChar c) (r : List UInt8) :
    parseStringRest (kb ++ 0x22 :: r) = some (k, r) := by
  have h := ConLeche.Json.parseStringRest_complete (ConLeche.Json.strChars_flatMap k.toList hp) r
  rw [String.ofList_toList, hb] at h
  exact h

/-- `line_win_at_tie` with the offsets named. -/
theorem line_at_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (h10 : 10 ∉ c)
    {i n j m : Nat} (hn : c.length = n) (hi : i ≤ n) (hj : o + i = j) (hm : o + n = m) :
    line (L.drop j) = c.drop i ++ line (L.drop m) := by
  subst hj hm hn
  exact line_win_at_tie h h10 i hi

omit [XHost] in
/-- `win_get_tie` with the offset named. -/
theorem win_at_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (i : Nat) {j : Nat}
    (hj : o + i = j) {b : BitVec 8} (hc : c[i]? = some (UInt8.ofBitVec b)) : L[j]? = some b := by
  subst hj; exact win_get_tie h i hc

omit [XHost] in
/-- `nolf_win_tie` with the offset named. -/
theorem nolf_at_tie {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (h10 : 10 ∉ c)
    (hno : 0x0A#8 ∉ L.take o) {m : Nat} (hm : o + c.length = m) : 0x0A#8 ∉ L.take m := by
  subst hm; exact nolf_win_tie h h10 hno

/-- The window from its second byte on. -/
theorem win_tail_tie {Z : List UInt8} {o : Nat} {b : UInt8} {c : List UInt8} (h : Win Z o (b :: c)) :
    Win Z (o + 1) c :=
  win_sub h 1 c (by simp) (by simp; omega)

omit [XHost] in
/-- The bytes of a key's window `"k":` hold no LF. -/
theorem kw10_tie {kb : List UInt8} (h10 : 10 ∉ kb) : 10 ∉ 0x22 :: kb ++ [0x22, 0x3A] := by
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton, not_or]
  exact ⟨by decide, h10, by decide, by decide, by simp⟩

omit [XHost] in
theorem kw_len_tie (kb : List UInt8) : (0x22 :: kb ++ [0x22, 0x3A]).length = kb.length + 3 := by simp

omit [XHost] in
theorem kw_drop1_tie (kb : List UInt8) : (0x22 :: kb ++ [0x22, 0x3A]).drop 1 = kb ++ [0x22, 0x3A] := rfl

omit [XHost] in
theorem kw_drop2_tie (kb : List UInt8) : (0x22 :: kb ++ [0x22, 0x3A]).drop (kb.length + 2) = [0x3A] := by
  show (kb ++ [0x22, 0x3A]).drop (kb.length + 1) = _
  rw [List.drop_append]
  simp

omit [XHost] in
theorem kw_get2_tie (kb : List UInt8) : (0x22 :: kb ++ [0x22, 0x3A])[kb.length + 2]? = some 0x3A := by
  show (kb ++ [0x22, 0x3A])[kb.length + 1]? = _
  rw [List.getElem?_append_right (by omega)]
  simp

/-! ## The keys of the line form -/

omit [XHost] in
theorem psr_ie_tie (r : List UInt8) : parseStringRest ([0x69, 0x65] ++ 0x22 :: r) = some ("ie", r) :=
  psr_key_tie _ _ (by decide) (by unfold ConLeche.Json.PlainChar; decide) r
omit [XHost] in
theorem psr_letE_tie (r : List UInt8) : parseStringRest ([0x6C, 0x65, 0x74, 0x45] ++ 0x22 :: r) = some ("letE", r) :=
  psr_key_tie _ _ (by decide) (by unfold ConLeche.Json.PlainChar; decide) r
omit [XHost] in
theorem psr_body_tie (r : List UInt8) : parseStringRest ([0x62, 0x6F, 0x64, 0x79] ++ 0x22 :: r) = some ("body", r) :=
  psr_key_tie _ _ (by decide) (by unfold ConLeche.Json.PlainChar; decide) r
omit [XHost] in
theorem psr_name_tie (r : List UInt8) : parseStringRest ([0x6E, 0x61, 0x6D, 0x65] ++ 0x22 :: r) = some ("name", r) :=
  psr_key_tie _ _ (by decide) (by unfold ConLeche.Json.PlainChar; decide) r
omit [XHost] in
theorem psr_nondep_tie (r : List UInt8) :
    parseStringRest ([0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70] ++ 0x22 :: r) = some ("nondep", r) :=
  psr_key_tie _ _ (by decide) (by unfold ConLeche.Json.PlainChar; decide) r
omit [XHost] in
theorem psr_type_tie (r : List UInt8) : parseStringRest ([0x74, 0x79, 0x70, 0x65] ++ 0x22 :: r) = some ("type", r) :=
  psr_key_tie _ _ (by decide) (by unfold ConLeche.Json.PlainChar; decide) r
omit [XHost] in
theorem psr_value_tie (r : List UInt8) :
    parseStringRest ([0x76, 0x61, 0x6C, 0x75, 0x65] ++ 0x22 :: r) = some ("value", r) :=
  psr_key_tie _ _ (by decide) (by unfold ConLeche.Json.PlainChar; decide) r

omit [XHost] in
theorem key_letE_tie : Key.ofString "letE" = .kLetE := by decide
omit [XHost] in
theorem key_nondep_tie : Key.ofString "nondep" = .kNondep := by decide
omit [XHost] in
theorem key_value_tie : Key.ofString "value" = .kValue := by decide

omit [XHost] in
/-- **The decoder on the line form**: the members `ie` and `letE` decode to the index `ie` and the `letE` record. -/
theorem dlm_tie (I B N Ty Vv : Nat) (D : Bool) :
    decodeLineMembers [("ie", .num (I : Int)), ("letE", .obj [("body", .num (B : Int)), ("name", .num (N : Int)),
      ("nondep", .bool D), ("type", .num (Ty : Int)), ("value", .num (Vv : Int))])] none .absent =
      .ok (some (.ie, I), .expr (.letE N Ty Vv B D)) := by
  simp [decodeLineMembers, decodeLineMember, key_letE_tie, ConLecheX86.Prove.F1.Canon.key_ie, decodeLet,
    decodeObject, decodeMembers, letFields, ConLecheX86.Prove.F1.Canon.key_body,
    ConLecheX86.Prove.F1.Canon.key_name, key_nondep_tie, ConLecheX86.Prove.F1.Canon.key_type, key_value_tie,
    Json.nat?, Json.bool?, Field.of, LinePayload.isAbsent, bind, Except.bind]
  rfl

/-! ## The region's cells, facts and goal -/

/-- LREC with the template's words 0 to 6 (the other five 0). -/
def lrT_tie (w0 w1 w2 w3 w4 w5 w6 : BitVec 64) : List (BitVec 64) :=
  [w0, w1, w2, w3, w4, w5, w6, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- The reader's cells `wiZ wi` with LREC `lr`. -/
def wiT_tie (wi : LImg) (lr : List (BitVec 64)) : LImg := { wiZ wi with lr := lr }

omit [XHost] in
/-- No LF before the cursor: 65 bytes from it are in the lend. -/
theorem lf65_tie {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) : i + 65 ≤ L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := h
  have := cur_le_r3 heL hno
  omega

omit [XHost] in
/-- A byte at or above 33 is not white space. -/
theorem isws_ge_tie {b : BitVec 8} (h : 33 ≤ b.toNat) : ConLeche.Json.isWs (UInt8.ofBitVec b) = false := by
  unfold ConLeche.Json.isWs
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro he <;> have := congrArg UInt8.toNat he <;> simp at this <;> omega

/-- The rest of the block `hTIe` after its call 6. -/
def rest6_tie : Program := ⸨prog|
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-! ## The statements of the parts -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
