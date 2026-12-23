import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.NatList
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
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)

variable [XHost]

/-! ## Helpers -/

/-- No LF among the first `N` bytes: none among the first `M ≤ N`. -/
theorem nolf_le_tc {L : List (BitVec 8)} {M N : Nat} (h : M ≤ N) (hN : 0x0A#8 ∉ L.take N) :
    0x0A#8 ∉ L.take M := by
  intro hm
  apply hN
  have e : L.take M = (L.take N).take M := by rw [List.take_take, Nat.min_eq_left h]
  rw [e] at hm
  exact List.mem_of_mem_take hm

/-- A byte of a window. -/
theorem win_byte_tc {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (hw : Win (bytesU L) o c) (j : Nat)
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

/-- A key of letters `P` (no backslash, no quote) and its closing quote at `a`: con-leche's string reader after
the opening quote. -/
theorem key_lit_tc {L : List (BitVec 8)} {a e : Nat} {P : List UInt8} {s : String}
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

/-- A byte that is not whitespace at `a`: `skipWs` leaves the line from `a`. -/
theorem ws_lit_tc {L : List (BitVec 8)} {a : Nat} {b : BitVec 8} (hb : L[a]? = some b) (hne : b ≠ 0x0A#8)
    (hws : ConLeche.Json.isWs (UInt8.ofBitVec b) = false) : skipWs (line (L.drop a)) = line (L.drop a) := by
  rw [line_cons_pj hb hne]
  simp [ConLeche.Json.skipWs, hws]

/-- A number: `skipWs` leaves it. -/
theorem ws_num_tc {l r : List UInt8} {v : Int} (h : parseNumber l = some (v, r)) : skipWs l = l := by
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

theorem nolf_win_tc {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : 0x0A#8 ∉ L.take o)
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

/-- A window in the line from `i`: the window in the line at `i + o`. -/
theorem win_drop_tc {L : List (BitVec 8)} {i o : Nat} {c : List UInt8} (h : Win (bytesU (L.drop i)) o c) :
    Win (bytesU L) (i + o) c := by
  unfold Win bytesU at *
  rw [List.map_drop, List.drop_drop] at h
  rw [Nat.add_comm]
  first | exact h | (rw [Nat.add_comm]; exact h)

/-- A list of naturals as JSON numbers: `natList?` gives it back. -/
theorem natList_numJ_tc (xs : List Nat) : (Json.arr (xs.map NatList.numJ)).natList? = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Json.natList?, List.map_cons, List.mapM_cons] at ih ⊢
    simp only [NatList.numJ, Json.nat?]
    simp [ih]

/-! ## The keys -/

theorem sb_const_tc : ConLeche.Json.strBody ([99, 111, 110, 115, 116] ++ [34]) = some ([99, 111, 110, 115, 116], []) := by
  simp [ConLeche.Json.strBody]
theorem ue_const_tc : ConLeche.Json.unescape [99, 111, 110, 115, 116] = some "const" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
theorem sb_name_tc : ConLeche.Json.strBody ([110, 97, 109, 101] ++ [34]) = some ([110, 97, 109, 101], []) := by
  simp [ConLeche.Json.strBody]
theorem ue_name_tc : ConLeche.Json.unescape [110, 97, 109, 101] = some "name" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
theorem sb_us_tc : ConLeche.Json.strBody ([117, 115] ++ [34]) = some ([117, 115], []) := by
  simp [ConLeche.Json.strBody]
theorem ue_us_tc : ConLeche.Json.unescape [117, 115] = some "us" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
theorem sb_ie_tc : ConLeche.Json.strBody ([105, 101] ++ [34]) = some ([105, 101], []) := by
  simp [ConLeche.Json.strBody]
theorem ue_ie_tc : ConLeche.Json.unescape [105, 101] = some "ie" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl

/-! ## The line -/

/-- **The line `{"const":{"name":N,"us":U},"ie":I}`**, read from the windows of its fixed bytes, the values of its
two numbers and its list: con-leche's object after `I`, at the line's last `}` at `c`. -/
theorem tconst_json_tc {L : List (BitVec 8)} {N I : Nat} {U : Json} {a b c : Nat}
    (h0 : Win (bytesU L) 0 [123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58])
    (ha : 17 < a)
    (hN : parseValue (line (L.drop 17)) = some (.num (N : Int), line (L.drop a)))
    (hNs : skipWs (line (L.drop 17)) = line (L.drop 17))
    (h1 : Win (bytesU L) a [44, 34, 117, 115, 34, 58, 91]) (hab : a + 6 < b)
    (hU : parseValue (line (L.drop (a + 6))) = some (U, line (L.drop b)))
    (h2 : Win (bytesU L) b [125, 44, 34, 105, 101, 34, 58]) (hbc : b + 7 < c)
    (hI : parseValue (line (L.drop (b + 7))) = some (.num (I : Int), line (L.drop c)))
    (hIs : skipWs (line (L.drop (b + 7))) = line (L.drop (b + 7)))
    (h3 : Win (bytesU L) c [125]) (hnl : 0x0A#8 ∉ L.take c) :
    LContA L [("const", .obj [("name", .num (N : Int)), ("us", U)]), ("ie", .num (I : Int))] c ∧
      skipWs (line (L.drop c)) = line (L.drop c) ∧ c < L.length := by
  have bc0 : L[c + 0]? = some 0x7D#8 := win_byte_tc h3 0 (b := 0x7D#8) rfl
  rw [Nat.add_zero] at bc0
  have hcL : c < L.length := lt_of_getElem_pj bc0
  have nl : ∀ j, j ≤ c → 0x0A#8 ∉ L.take j := fun j hj => nolf_le_tc hj hnl
  have b0 : L[0 + 0]? = some 0x7B#8 := win_byte_tc h0 0 (b := 0x7B#8) rfl
  have b1 : L[0 + 1]? = some 0x22#8 := win_byte_tc h0 1 (b := 0x22#8) rfl
  have b8 : L[0 + 8]? = some 0x3A#8 := win_byte_tc h0 8 (b := 0x3A#8) rfl
  have b9 : L[0 + 9]? = some 0x7B#8 := win_byte_tc h0 9 (b := 0x7B#8) rfl
  have b10 : L[0 + 10]? = some 0x22#8 := win_byte_tc h0 10 (b := 0x22#8) rfl
  have b16 : L[0 + 16]? = some 0x3A#8 := win_byte_tc h0 16 (b := 0x3A#8) rfl
  simp only [Nat.zero_add] at b0 b1 b8 b9 b10 b16
  have w0 : skipWs (line (L.drop 0)) = line (L.drop 0) := ws_lit_tc b0 (by decide) rfl
  have w1 : skipWs (line (L.drop 1)) = line (L.drop 1) := ws_lit_tc b1 (by decide) rfl
  have w8 : skipWs (line (L.drop 8)) = line (L.drop 8) := ws_lit_tc b8 (by decide) rfl
  have w9 : skipWs (line (L.drop 9)) = line (L.drop 9) := ws_lit_tc b9 (by decide) rfl
  have w10 : skipWs (line (L.drop 10)) = line (L.drop 10) := ws_lit_tc b10 (by decide) rfl
  have w16 : skipWs (line (L.drop 16)) = line (L.drop 16) := ws_lit_tc b16 (by decide) rfl
  rw [List.drop_zero] at w0
  have k0 : parseStringRest (line (L.drop (1 + 1))) = some ("const", line (L.drop 8)) :=
    key_lit_tc sb_const_tc ue_const_tc (win_sub h0 2 ([99, 111, 110, 115, 116] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 8 (by omega))
  have s0 : LCont L [] 1 := lcont_open_pj (c0 := 0) (by rw [List.drop_zero]; exact w0) b0 w1 (by omega) (nl 1 (by omega))
  obtain ⟨m0, -⟩ := lmem_key_pj (k := "const") (c := 1) (e := 8) (c2 := 8) (cv := 9) s0 k0 b1 w8 b8 w9 (by omega)
    (nl 9 (by omega)) (by omega)
  have o0 : OCont L 9 [] 10 := ocont_open_pj b9 w10
  have k1 : parseStringRest (line (L.drop (10 + 1))) = some ("name", line (L.drop 16)) :=
    key_lit_tc sb_name_tc ue_name_tc (win_sub h0 11 ([110, 97, 109, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 16 (by omega))
  obtain ⟨om0, -⟩ := omem_key_pj (k := "name") (c := 10) (e := 16) (c2 := 16) (cv := 17) o0 k1 b10 w16 b16 hNs
    (by omega) (nl 17 (by omega)) (by omega)
  have o1 := om0 (.num (N : Int)) a (by omega) (by omega) (nl a (by omega)) hN
  have ba : L[a + 0]? = some 0x2C#8 := win_byte_tc h1 0 (b := 0x2C#8) rfl
  have ba1 : L[a + 1]? = some 0x22#8 := win_byte_tc h1 1 (b := 0x22#8) rfl
  have ba5 : L[a + 5]? = some 0x3A#8 := win_byte_tc h1 5 (b := 0x3A#8) rfl
  have ba6 : L[a + 6]? = some 0x5B#8 := win_byte_tc h1 6 (b := 0x5B#8) rfl
  rw [Nat.add_zero] at ba
  have o2 := oconta_comma_pj o1 (ws_lit_tc ba (by decide) rfl) ba (ws_lit_tc ba1 (by decide) rfl) (by omega)
    (nl (a + 1) (by omega))
  have k2 : parseStringRest (line (L.drop (a + 1 + 1))) = some ("us", line (L.drop (a + 5))) :=
    key_lit_tc sb_us_tc ue_us_tc (win_sub h1 2 ([117, 115] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 5) (by omega))
  obtain ⟨om1, -⟩ := omem_key_pj (k := "us") (c := a + 1) (e := a + 5) (c2 := a + 5) (cv := a + 6) o2 k2 ba1
    (ws_lit_tc ba5 (by decide) rfl) ba5 (ws_lit_tc ba6 (by decide) rfl) (by omega) (nl (a + 6) (by omega))
    (by omega)
  have o3 := om1 U b (by omega) (by omega) (nl b (by omega)) hU
  have bb : L[b + 0]? = some 0x7D#8 := win_byte_tc h2 0 (b := 0x7D#8) rfl
  have bb1 : L[b + 1]? = some 0x2C#8 := win_byte_tc h2 1 (b := 0x2C#8) rfl
  have bb2 : L[b + 2]? = some 0x22#8 := win_byte_tc h2 2 (b := 0x22#8) rfl
  have bb6 : L[b + 6]? = some 0x3A#8 := win_byte_tc h2 6 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bb
  have pv := oconta_close_pj o3 (ws_lit_tc bb (by decide) rfl) bb (nl (b + 1) (by omega))
  have s1 := m0 _ (b + 1) (by omega) (by omega) (nl (b + 1) (by omega)) pv
  have s2 := lconta_comma_pj s1 (ws_lit_tc bb1 (by decide) rfl) bb1 (ws_lit_tc bb2 (by decide) rfl) (by omega)
    (nl (b + 2) (by omega))
  have k3 : parseStringRest (line (L.drop (b + 2 + 1))) = some ("ie", line (L.drop (b + 6))) :=
    key_lit_tc sb_ie_tc ue_ie_tc (win_sub h2 3 ([105, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (b + 6) (by omega))
  obtain ⟨m1, -⟩ := lmem_key_pj (k := "ie") (c := b + 2) (e := b + 6) (c2 := b + 6) (cv := b + 7) s2 k3 bb2
    (ws_lit_tc bb6 (by decide) rfl) bb6 hIs (by omega) (nl (b + 7) (by omega)) (by omega)
  have s3 := m1 (.num (I : Int)) c (by omega) (by omega) hnl hI
  refine ⟨?_, ws_lit_tc bc0 (by decide) rfl, hcL⟩
  simpa using s3

/-- The line `{"const":{"name":N,"us":U},"ie":I}` decodes to the constant `N` with the levels `U` at index `I`. -/
theorem tconst_dec_tc (N I : Nat) (us : List Nat) :
    decodeLineMembers [("const", .obj [("name", .num (N : Int)), ("us", .arr (us.map NatList.numJ))]),
      ("ie", .num (I : Int))] none .absent = .ok (some (.ie, I), .expr (.const N us)) := by
  have e1 : Key.ofString "const" = .kConst := by decide +kernel
  have e2 : Key.ofString "ie" = .kIe := by decide +kernel
  have e3 : Key.ofString "name" = .kName := by decide +kernel
  have e4 : Key.ofString "us" = .kUs := by decide +kernel
  have hl := natList_numJ_tc us
  have h3 : ((3 : UInt32) &&& 3) = 3 := by decide
  simp [decodeLineMembers, decodeLineMember, e1, e2, decodeConst, decodeObject, decodeMembers, constFields,
    e3, e4, Json.nat?, hl, LinePayload.isAbsent, Field.of]
  simp only [bind, Except.bind]
  rw [if_pos h3]

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
