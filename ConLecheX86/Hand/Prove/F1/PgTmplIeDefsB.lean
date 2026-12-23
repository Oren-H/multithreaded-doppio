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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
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
/-- `skipWs` of a list whose head is not white space. -/
theorem skip_cons_tie {l r : List UInt8} {b : UInt8} (he : l = b :: r) (hb : ConLeche.Json.isWs b = false) :
    skipWs l = l := by
  subst he
  simp [ConLeche.Json.skipWs, List.dropWhile_cons, hb]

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

/-- **A key at its quote `c`** (the window `"k":`, no white space) and the value's first byte not white space:
what `lmem_key_pj` and `omem_key_pj` ask of the bytes. -/
theorem key_facts_tie {L : List (BitVec 8)} {c : Nat} {kb : List UInt8} {k : String}
    (w : Win (bytesU L) c (0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c) :
    parseStringRest (line (L.drop (c + 1))) = some (k, line (L.drop (c + kb.length + 2))) ∧
      L[c]? = some 0x22#8 ∧
      skipWs (line (L.drop (c + kb.length + 2))) = line (L.drop (c + kb.length + 2)) ∧
      L[c + kb.length + 2]? = some 0x3A#8 ∧ 0x0A#8 ∉ L.take (c + kb.length + 3) := by
  have h10' := kw10_tie h10
  have hlen := kw_len_tie kb
  have l1 := line_at_tie w h10' hlen (i := 1) (by omega) rfl (m := c + kb.length + 3) (by omega)
  have l2 := line_at_tie w h10' hlen (i := kb.length + 2) (by omega) (j := c + kb.length + 2) (by omega)
    (m := c + kb.length + 3) (by omega)
  rw [kw_drop1_tie] at l1
  rw [kw_drop2_tie] at l2
  refine ⟨?_, win_at_tie w 0 (by omega) rfl, skip_cons_tie (b := 0x3A) (by rw [l2]; rfl) (by decide),
    win_at_tie w (kb.length + 2) (by omega) (by rw [kw_get2_tie]; rfl), nolf_at_tie w h10' hno (by omega)⟩
  rw [l1, l2]
  simpa using hks (0x3A :: line (L.drop (c + kb.length + 3)))

/-- **A key at its quote `c`**: the key's member (line level). -/
theorem lmem_win_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {c : Nat} {kb : List UInt8} {k : String}
    (hk : LCont L kvs c) (w : Win (bytesU L) c (0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + kb.length + 3))) = line (L.drop (c + kb.length + 3)))
    (hlt : c + kb.length + 3 < L.length) :
    LMem L kvs k (c + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + kb.length + 3) := by
  obtain ⟨hs, hq, h1, hcol, hno'⟩ := key_facts_tie w h10 hks hno
  exact ⟨(lmem_key_pj hk hs hq h1 hcol hv hlt hno' ⟨by omega, by omega, by omega⟩).1, hno'⟩

/-- **A key at its quote `c`** (the payload object, its `{` at `c1`). -/
theorem omem_win_tie {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c : Nat} {kb : List UInt8}
    {k : String}
    (hk : OCont L c1 okvs c) (w : Win (bytesU L) c (0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + kb.length + 3))) = line (L.drop (c + kb.length + 3)))
    (hlt : c + kb.length + 3 < L.length) :
    OMem L c1 okvs k (c + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + kb.length + 3) := by
  obtain ⟨hs, hq, h1, hcol, hno'⟩ := key_facts_tie w h10 hks hno
  exact ⟨(omem_key_pj hk hs hq h1 hcol hv hlt hno' ⟨by omega, by omega, by omega⟩).1, hno'⟩

/-- The separator `,` at `c` and the next key's quote after it: the bytes `comma` lemmas ask. -/
theorem comma_facts_tie {L : List (BitVec 8)} {c : Nat} {d : List UInt8} (w : Win (bytesU L) c (0x2C :: 0x22 :: d))
    (h10 : 10 ∉ d) (hno : 0x0A#8 ∉ L.take c) :
    skipWs (line (L.drop c)) = line (L.drop c) ∧ L[c]? = some 0x2C#8 ∧
      skipWs (line (L.drop (c + 1))) = line (L.drop (c + 1)) ∧ c + 1 < L.length ∧ 0x0A#8 ∉ L.take (c + 1) := by
  have h10' : 10 ∉ 0x2C :: 0x22 :: d := by simp only [List.mem_cons, not_or]; exact ⟨by decide, by decide, h10⟩
  have l0 := line_win_tie w h10'
  have l1 := line_at_tie w h10' (n := d.length + 2) (by simp) (i := 1) (by omega) rfl rfl
  have hb : L[c]? = some 0x2C#8 := win_at_tie w 0 (by omega) rfl
  have hlen := win_len_tie w (by simp)
  simp only [List.length_cons] at hlen
  refine ⟨skip_cons_tie (b := 0x2C) (by rw [l0]; rfl) (by decide), hb,
    skip_cons_tie (b := 0x22) (by rw [l1]; rfl) (by decide), by omega, nolf_succ_pj hno hb (by decide)⟩

/-- **A key after a member's value at `c`**: the window `,"k":` (no white space): the key's member (line level). -/
theorem lmem_comma_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {c : Nat} {kb : List UInt8} {k : String}
    (hk : LContA L kvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + 1 + kb.length + 3))) = line (L.drop (c + 1 + kb.length + 3)))
    (hlt : c + 1 + kb.length + 3 < L.length) :
    LMem L kvs k (c + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + 1 + kb.length + 3) := by
  obtain ⟨h0, hb, h1, hc1, hno1⟩ := comma_facts_tie w (by simpa using kw10_tie h10) hno
  exact lmem_win_tie (lconta_comma_pj hk h0 hb h1 hc1 hno1) (win_tail_tie w) h10 hks hno1 hv hlt

/-- **A key after a member's value at `c`** (the payload object): the window `,"k":`. -/
theorem omem_comma_tie {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c : Nat} {kb : List UInt8}
    {k : String}
    (hk : OContA L c1 okvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + 1 + kb.length + 3))) = line (L.drop (c + 1 + kb.length + 3)))
    (hlt : c + 1 + kb.length + 3 < L.length) :
    OMem L c1 okvs k (c + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + 1 + kb.length + 3) := by
  obtain ⟨h0, hb, h1, hc1, hno1⟩ := comma_facts_tie w (by simpa using kw10_tie h10) hno
  exact omem_win_tie (oconta_comma_pj hk h0 hb h1 hc1 hno1) (win_tail_tie w) h10 hks hno1 hv hlt

/-- **The payload object's `{` at `c1` and its first key**: the window `{"k":`. -/
theorem omem_open_tie {L : List (BitVec 8)} {c1 : Nat} {kb : List UInt8} {k : String}
    (w : Win (bytesU L) c1 (0x7B :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c1)
    (hv : skipWs (line (L.drop (c1 + 1 + kb.length + 3))) = line (L.drop (c1 + 1 + kb.length + 3)))
    (hlt : c1 + 1 + kb.length + 3 < L.length) :
    OMem L c1 [] k (c1 + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c1 + 1 + kb.length + 3) := by
  have w1 := win_tail_tie w
  have l1 := line_win_tie w1 (kw10_tie h10)
  have hb : L[c1]? = some 0x7B#8 := win_at_tie w 0 (by omega) rfl
  have hno1 : 0x0A#8 ∉ L.take (c1 + 1) := nolf_succ_pj hno hb (by decide)
  exact omem_win_tie (ocont_open_pj hb (skip_cons_tie (b := 0x22) (by rw [l1]; rfl) (by decide))) w1 h10 hks hno1
    hv hlt

/-- **The line's `{` at 0 and its first key**: the window `{"k":`. -/
theorem lmem_open_tie {L : List (BitVec 8)} {kb : List UInt8} {k : String}
    (w : Win (bytesU L) 0 (0x7B :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r))
    (hv : skipWs (line (L.drop (0 + 1 + kb.length + 3))) = line (L.drop (0 + 1 + kb.length + 3)))
    (hlt : 0 + 1 + kb.length + 3 < L.length) :
    LMem L [] k (0 + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (0 + 1 + kb.length + 3) := by
  have w1 := win_tail_tie w
  have l0 := line_win_tie w (by simpa using kw10_tie h10)
  have l1 := line_win_tie w1 (kw10_tie h10)
  have hb : L[0]? = some 0x7B#8 := win_at_tie w 0 rfl rfl
  have hno1 : 0x0A#8 ∉ L.take (0 + 1) := nolf_succ_pj (by simp) hb (by decide)
  have h0 : skipWs (line L) = line (L.drop 0) := by
    rw [List.drop_zero]
    exact skip_cons_tie (b := 0x7B) (by rw [← List.drop_zero (l := L), l0]; rfl) (by decide)
  exact lmem_win_tie (lcont_open_pj h0 hb (skip_cons_tie (b := 0x22) (by rw [l1]; rfl) (by decide)) (by omega) hno1)
    w1 h10 hks hno1 hv hlt

/-- **The payload object's `}` at `c` and the line's `}` after it** (the window `}}`): the line member whose value
is the object stands after the object. -/
theorem lconta_close2_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {k : String} {c1 : Nat}
    {okvs : List (String × Json)} {c : Nat}
    (hlm : LMem L kvs k c1) (hk : OContA L c1 okvs c) (w : Win (bytesU L) c [0x7D, 0x7D]) (hno : 0x0A#8 ∉ L.take c)
    (hc1 : c1 ≤ c) :
    LContA L (kvs ++ [(k, .obj okvs)]) (c + 1) ∧ 0x0A#8 ∉ L.take (c + 1) ∧ c + 1 < L.length ∧
      skipWs (line (L.drop (c + 1))) = line (L.drop (c + 1)) := by
  have l0 := line_win_tie w (by decide)
  have l1 := line_at_tie w (by decide) (n := 2) rfl (i := 1) (by decide) rfl rfl
  have hb : L[c]? = some 0x7D#8 := win_at_tie w 0 (by omega) rfl
  have hno1 : 0x0A#8 ∉ L.take (c + 1) := nolf_succ_pj hno hb (by decide)
  have hlen := win_len_tie w (by simp)
  simp only [List.length_cons, List.length_nil] at hlen
  have hpv := oconta_close_pj hk (skip_cons_tie (b := 0x7D) (by rw [l0]; rfl) (by decide)) hb hno1
  exact ⟨hlm _ _ (by omega) (by omega) hno1 hpv, hno1, by omega,
    skip_cons_tie (b := 0x7D) (by rw [l1]; rfl) (by decide)⟩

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

/-- The facts of the cut `tie` that hold all through its region (the frame, the image facts of `wiZ wi`, `first`
false, rbx at the line, r12 = 0, rbp = LREC). -/
def HC_tie (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (wi : LImg) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ ZImg V cap pre x t (wiZ wi) ∧ x.fl = 0 ∧ s.regs.rbx.toBitVec = x.base ∧
    s.regs.r12.toBitVec = 0#64 ∧ s.regs.rbp.toBitVec = s.regs.r14.toBitVec + 1280#64

theorem hc_mv_tie {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {wi : LImg} {s s' : MachineData}
    (h : HC_tie dc x t wi s) (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (hdf : s'.df = false) : HC_tie dc x t wi s' := by
  obtain ⟨⟨hsp0, hal, h140, h150, -, hkept, hLA, hrL, hstk, hdc⟩, hz, hf, hbx0, h120, hbp0⟩ := h
  refine ⟨⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hkept, hLA, hrL,
    hstk, hdc⟩, hz, hf, by rw [hbx]; exact hbx0, by rw [h12]; exact h120, by rw [hbp, h14]; exact hbp0⟩

/-- The image facts of `wiZ wi` with any LREC of 12 words. -/
theorem zimg_tie {x : RArgs V cap pre} {t : MachineData} {wi : LImg} {lr : List (BitVec 64)}
    (h : ZImg V cap pre x t (wiZ wi)) (hl : lr.length = 12) : ZImg V cap pre x t (wiT_tie wi lr) :=
  ⟨pok_lr_r3 h.1 hl, pacc_lr_r3 h.2.1, h.2.2⟩

/-- At a mismatch after the first LREC write: what the cut `rz` asks of the registers. -/
theorem rz_pre_tie {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {wi : LImg} {s s' : MachineData}
    (h : HC_tie dc x t wi s) (lr : List (BitVec 64)) (hl : lr.length = 12) (hsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx)
    (h12 : s'.regs.r12 = s.regs.r12) (hdf : s'.df = false) :
    FRegs V cap pre dc x t s' ∧ ZImg V cap pre x t (wiT_tie wi lr) ∧ x.fl = 0 ∧
      s'.regs.rbx.toBitVec = x.base ∧ s'.regs.r12.toBitVec = 0#64 := by
  have h' := hc_mv_tie (s' := { s' with regs := { s'.regs with rbp := s.regs.rbp } }) h hsp h14 h15 hbx rfl h12 hdf
  exact ⟨h'.1, zimg_tie h.2.1 hl, h.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩

/-- The region's goal from a point of the block `hTIe`: the rest `p` of the block, from the state `s` with the
memory `M`, reaches the head's end `T` or a cut below the measure of `tie`. -/
def G_tie (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTThm.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDef.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefLp.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIe.length)) s'
      ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)

/-- A WP goal on a weaker memory assertion. -/
theorem wpS_ent_tie {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B : SepProp} (hAB : A ⊢ B) (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => h m (Satisfies.mono hAB hm)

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

omit [XHost] in
/-- The byte a `cmpb $n` / `jb` passed (`n ≥ 33`): the line from it starts with no white space. -/
theorem byte_ws_tie {L : List (BitVec 8)} {o n : Nat} (hlt : o < L.length) (hn : 33 ≤ n) (hn8 : n < 256)
    (hc : BitVec.ult (wordOfBytes .W8 (List.take 1 (List.drop o L))) (BitVec.ofNat 8 n) = false) :
    skipWs (line (L.drop o)) = line (L.drop o) := by
  rw [ConLecheX86.Prove.F1.take1_of_lt hlt, wob8_r3] at hc
  have hge : n ≤ L[o].toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, Width.bits] at hc; omega
  have hne : L[o] ≠ 0x0A#8 := fun e => by rw [e] at hge; simp at hge; omega
  rw [line_cons_pj (List.getElem?_eq_getElem hlt) hne]
  exact skip_cons_tie rfl (isws_ge_tie (by omega))

/-- The rest of the block `hTIe` after its call 1. -/
def rest1_tie : Program := ⸨prog|
  movq %rax, 8(%rbp)
  movabsq $4188986969628090924, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  movabsq $4189044075680375419, %rcx
  cmpq %rcx, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 16(%rdx)
  jb pg_line__rezero
  leaq 16(%rdx), %rdi
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 16(%rbp)
  movabsq $8098989930374373932, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 8(%rdx)
  jne pg_line__rezero
  cmpb $33, 10(%rdx)
  jb pg_line__rezero
  leaq 10(%rdx), %rdi
  callq pi_bool
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIe` after its call 2. -/
def rest2_tie : Program := ⸨prog|
  movq %rax, 40(%rbp)
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 16(%rbp)
  movabsq $8098989930374373932, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 8(%rdx)
  jne pg_line__rezero
  cmpb $33, 10(%rdx)
  jb pg_line__rezero
  leaq 10(%rdx), %rdi
  callq pi_bool
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIe` after its call 3. -/
def rest3_tie : Program := ⸨prog|
  movq %rax, 16(%rbp)
  movabsq $8098989930374373932, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 8(%rdx)
  jne pg_line__rezero
  cmpb $33, 10(%rdx)
  jb pg_line__rezero
  leaq 10(%rdx), %rdi
  callq pi_bool
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIe` after its call 4. -/
def rest4_tie : Program := ⸨prog|
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIe` after its call 5. -/
def rest5_tie : Program := ⸨prog|
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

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

/-- **The statement of part 1** (`p1_tie`): from the state `s` after the first `ps_nat` returned `I` (the line `{"ie":I` read, `rdx` after it); LREC as `pg_line__zero` left it, the rest of the block `hTIe`
(`rest1_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P1_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I a1 : Nat},
    LContA x.L [("ie", .num (I : Int))] a1 → 0x0A#8 ∉ x.L.take a1 →
    s.regs.rax.toBitVec.toNat = I → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a1 →
    G_tie k room dc x R ra t T rest1_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiZ wi)) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 2** (`p2_tie`): from the state `s` after `ps_nat` returned `B` (the letE object `{` at `c1`, its member `body` read); LREC word 1 = `I`, the rest of the block `hTIe`
(`rest2_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P2_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B c1 a : Nat} {w1 : BitVec 64},
    w1.toNat = I → LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    s.regs.rax.toBitVec.toNat = B → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest2_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 0#64 0#64 0#64 0#64 0#64))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 3** (`p3_tie`): from the state `s` after `ps_nat` returned `N` (members `body`, `name` read); LREC words 1, 5 = `I`, `B`, the rest of the block `hTIe`
(`rest3_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P3_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N c1 a : Nat} {w1 w5 : BitVec 64},
    w1.toNat = I → w5.toNat = B → LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    s.regs.rax.toBitVec.toNat = N → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest3_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 0#64 0#64 0#64 w5 0#64))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 4** (`p4_tie`): from the state `s` after `pi_bool` returned `D` (members up to `nondep` read); LREC words 1, 2, 5 = `I`, `N`, `B`, the rest of the block `hTIe`
(`rest4_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P4_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N c1 a : Nat} {D : Bool} {w1 w2 w5 : BitVec 64},
    w1.toNat = I → w2.toNat = N → w5.toNat = B → LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int)), ("nondep", .bool D)] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    s.regs.rax.toBitVec.toNat = D.toNat → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest4_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 w2 0#64 0#64 w5 0#64))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 5** (`p5_tie`): from the state `s` after `ps_nat` returned `Ty` (members up to `type` read); LREC words 1, 2, 5, 6 = `I`, `N`, `B`, `D`, the rest of the block `hTIe`
(`rest5_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P5_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N Ty c1 a : Nat} {D : Bool} {w1 w2 w5 w6 : BitVec 64},
    w1.toNat = I → w2.toNat = N → w5.toNat = B → w6.toNat = D.toNat →
    LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int)), ("nondep", .bool D), ("type", .num (Ty : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    s.regs.rax.toBitVec.toNat = Ty → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest5_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 w2 0#64 0#64 w5 w6))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 6** (`p6_tie`): from the state `s` after the last `ps_nat` returned `Vv` (all five members read, `rdx` at the closing `}}`); LREC words 1, 2, 3, 5, 6 = `I`, `N`, `Ty`, `B`, `D`, the rest of the block `hTIe`
(`rest6_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P6_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N Ty Vv c1 a : Nat} {D : Bool} {w1 w2 w3 w5 w6 : BitVec 64},
    w1.toNat = I → w2.toNat = N → w3.toNat = Ty → w5.toNat = B → w6.toNat = D.toNat →
    LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int)), ("nondep", .bool D), ("type", .num (Ty : Int)),
        ("value", .num (Vv : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    s.regs.rax.toBitVec.toNat = Vv → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest6_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 w2 w3 0#64 w5 w6))) w16 w24 s.regs.rsp.toBitVec)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
