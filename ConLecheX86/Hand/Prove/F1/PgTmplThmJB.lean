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

omit [XHost] in
/-- No LF among the first `N` bytes: none among the first `M ≤ N`. -/
theorem nolf_le_th {L : List (BitVec 8)} {M N : Nat} (h : M ≤ N) (hN : 0x0A#8 ∉ L.take N) :
    0x0A#8 ∉ L.take M := by
  intro hm
  apply hN
  have e : L.take M = (L.take N).take M := by rw [List.take_take, Nat.min_eq_left h]
  rw [e] at hm
  exact List.mem_of_mem_take hm

omit [XHost] in
/-- A byte of a window. -/
theorem win_byte_th {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (hw : Win (bytesU L) o c) (j : Nat)
    {b : BitVec 8} (hj : c[j]? = some (UInt8.ofBitVec b)) : L[o + j]? = some b := by
  unfold Win at hw
  have h1 : ((bytesU L).drop o).take c.length = c := hw
  have hjl : j < c.length := by
    rcases Nat.lt_or_ge j c.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have h2 : (bytesU L)[o + j]? = some (UInt8.ofBitVec b) := by
    rw [← hj, ← h1, List.getElem?_take, ite_eq_left hjl, List.getElem?_drop]
  simp only [bytesU, List.getElem?_map] at h2
  cases hL : L[o + j]? with
  | none => rw [hL] at h2; cases h2
  | some b' =>
    rw [hL] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    have := congrArg UInt8.toBitVec h2
    simp only at this
    rw [this]

omit [XHost] in
/-- A key of letters `P` (no backslash, no quote) and its closing quote at `a`: con-leche's string reader after
the opening quote. -/
theorem key_lit_th {L : List (BitVec 8)} {a e : Nat} {P : List UInt8} {s : String}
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
theorem ws_lit_th {L : List (BitVec 8)} {a : Nat} {b : BitVec 8} (hb : L[a]? = some b) (hne : b ≠ 0x0A#8)
    (hws : ConLeche.Json.isWs (UInt8.ofBitVec b) = false) : skipWs (line (L.drop a)) = line (L.drop a) := by
  rw [line_cons_pj hb hne]
  simp [ConLeche.Json.skipWs, hws]

omit [XHost] in
theorem nolf_win_th {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : 0x0A#8 ∉ L.take o)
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

omit [XHost] in
/-- A window in the line from `i`: the window in the line at `i + o`. -/
theorem win_drop_th {L : List (BitVec 8)} {i o : Nat} {c : List UInt8} (h : Win (bytesU (L.drop i)) o c) :
    Win (bytesU L) (i + o) c := by
  unfold Win bytesU at *
  rw [List.map_drop, List.drop_drop] at h
  rw [Nat.add_comm]
  first | exact h | (rw [Nat.add_comm]; exact h)

omit [XHost] in
/-- A list of naturals as JSON numbers: `natList?` gives it back. -/
theorem natList_numJ_th (xs : List Nat) : (Json.arr (xs.map NatList.numJ)).natList? = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Json.natList?, List.map_cons, List.mapM_cons] at ih ⊢
    simp only [NatList.numJ, Json.nat?]
    simp [ih]

/-! ## The keys -/

omit [XHost] in
theorem sb_thm_th : ConLeche.Json.strBody ([116, 104, 109] ++ [34]) = some ([116, 104, 109], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_thm_th : ConLeche.Json.unescape [116, 104, 109] = some "thm" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_all_th : ConLeche.Json.strBody ([97, 108, 108] ++ [34]) = some ([97, 108, 108], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_all_th : ConLeche.Json.unescape [97, 108, 108] = some "all" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_lps_th : ConLeche.Json.strBody ([108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] ++ [34]) =
    some ([108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_lps_th : ConLeche.Json.unescape [108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] =
    some "levelParams" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_name_th : ConLeche.Json.strBody ([110, 97, 109, 101] ++ [34]) = some ([110, 97, 109, 101], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_name_th : ConLeche.Json.unescape [110, 97, 109, 101] = some "name" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_type_th : ConLeche.Json.strBody ([116, 121, 112, 101] ++ [34]) = some ([116, 121, 112, 101], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_type_th : ConLeche.Json.unescape [116, 121, 112, 101] = some "type" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_value_th : ConLeche.Json.strBody ([118, 97, 108, 117, 101] ++ [34]) =
    some ([118, 97, 108, 117, 101], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_value_th : ConLeche.Json.unescape [118, 97, 108, 117, 101] = some "value" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl

/-! ## The line -/

/-- **The line `{"thm":{"all":A,"levelParams":P,"name":N,"type":T,"value":V}}`**, read from the windows of its
fixed bytes and the values of its two lists and three numbers: con-leche's line after its one member, at the
line's last `}` at `e + 1`. -/
theorem tthm_json_th {L : List (BitVec 8)} {N T V : Nat} {A P : Json} {a b c d e : Nat}
    (h0 : Win (bytesU L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91])
    (ha : 14 < a)
    (hA : parseValue (line (L.drop 14)) = some (A, line (L.drop a)))
    (h1 : Win (bytesU L) a [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hab : a + 15 < b)
    (hP : parseValue (line (L.drop (a + 15))) = some (P, line (L.drop b)))
    (h2 : Win (bytesU L) b [44, 34, 110, 97, 109, 101, 34, 58]) (hbc : b + 8 < c)
    (hN : parseValue (line (L.drop (b + 8))) = some (.num (N : Int), line (L.drop c)))
    (hNs : skipWs (line (L.drop (b + 8))) = line (L.drop (b + 8)))
    (h3 : Win (bytesU L) c [44, 34, 116, 121, 112, 101, 34, 58]) (hcd : c + 8 < d)
    (hT : parseValue (line (L.drop (c + 8))) = some (.num (T : Int), line (L.drop d)))
    (hTs : skipWs (line (L.drop (c + 8))) = line (L.drop (c + 8)))
    (h4 : Win (bytesU L) d [44, 34, 118, 97, 108, 117, 101, 34, 58]) (hde : d + 9 < e)
    (hV : parseValue (line (L.drop (d + 9))) = some (.num (V : Int), line (L.drop e)))
    (hVs : skipWs (line (L.drop (d + 9))) = line (L.drop (d + 9)))
    (h5 : Win (bytesU L) e [125, 125]) (hnl : 0x0A#8 ∉ L.take e) :
    LContA L [("thm", .obj [("all", A), ("levelParams", P), ("name", .num (N : Int)), ("type", .num (T : Int)),
        ("value", .num (V : Int))])] (e + 1) ∧
      skipWs (line (L.drop (e + 1))) = line (L.drop (e + 1)) ∧ 0x0A#8 ∉ L.take (e + 1) ∧ e + 1 < L.length := by
  have be : L[e + 0]? = some 0x7D#8 := win_byte_th h5 0 (b := 0x7D#8) rfl
  have be1 : L[e + 1]? = some 0x7D#8 := win_byte_th h5 1 (b := 0x7D#8) rfl
  rw [Nat.add_zero] at be
  have hn1 : 0x0A#8 ∉ L.take (e + 1) := nolf_succ_pj hnl be (by decide)
  have hlen : e + 1 < L.length := lt_of_getElem_pj be1
  have nl : ∀ j, j ≤ e + 1 → 0x0A#8 ∉ L.take j := fun j hj => nolf_le_th hj hn1
  have b0 : L[0 + 0]? = some 0x7B#8 := win_byte_th h0 0 (b := 0x7B#8) rfl
  have b1 : L[0 + 1]? = some 0x22#8 := win_byte_th h0 1 (b := 0x22#8) rfl
  have b6 : L[0 + 6]? = some 0x3A#8 := win_byte_th h0 6 (b := 0x3A#8) rfl
  have b7 : L[0 + 7]? = some 0x7B#8 := win_byte_th h0 7 (b := 0x7B#8) rfl
  have b8 : L[0 + 8]? = some 0x22#8 := win_byte_th h0 8 (b := 0x22#8) rfl
  have b13 : L[0 + 13]? = some 0x3A#8 := win_byte_th h0 13 (b := 0x3A#8) rfl
  have b14 : L[0 + 14]? = some 0x5B#8 := win_byte_th h0 14 (b := 0x5B#8) rfl
  simp only [Nat.zero_add] at b0 b1 b6 b7 b8 b13 b14
  have w0 : skipWs (line (L.drop 0)) = line (L.drop 0) := ws_lit_th b0 (by decide) rfl
  have w1 : skipWs (line (L.drop 1)) = line (L.drop 1) := ws_lit_th b1 (by decide) rfl
  have w6 : skipWs (line (L.drop 6)) = line (L.drop 6) := ws_lit_th b6 (by decide) rfl
  have w7 : skipWs (line (L.drop 7)) = line (L.drop 7) := ws_lit_th b7 (by decide) rfl
  have w8 : skipWs (line (L.drop 8)) = line (L.drop 8) := ws_lit_th b8 (by decide) rfl
  have w13 : skipWs (line (L.drop 13)) = line (L.drop 13) := ws_lit_th b13 (by decide) rfl
  have w14 : skipWs (line (L.drop 14)) = line (L.drop 14) := ws_lit_th b14 (by decide) rfl
  rw [List.drop_zero] at w0
  have k0 : parseStringRest (line (L.drop (1 + 1))) = some ("thm", line (L.drop 6)) :=
    key_lit_th sb_thm_th ue_thm_th (win_sub h0 2 ([116, 104, 109] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 6 (by omega))
  have s0 : LCont L [] 1 := lcont_open_pj (c0 := 0) (by rw [List.drop_zero]; exact w0) b0 w1 (by omega) (nl 1 (by omega))
  obtain ⟨m0, -⟩ := lmem_key_pj (k := "thm") (c := 1) (e := 6) (c2 := 6) (cv := 7) s0 k0 b1 w6 b6 w7 (by omega)
    (nl 7 (by omega)) (by omega)
  have o0 : OCont L 7 [] 8 := ocont_open_pj b7 w8
  have k1 : parseStringRest (line (L.drop (8 + 1))) = some ("all", line (L.drop 13)) :=
    key_lit_th sb_all_th ue_all_th (win_sub h0 9 ([97, 108, 108] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 13 (by omega))
  obtain ⟨om0, -⟩ := omem_key_pj (k := "all") (c := 8) (e := 13) (c2 := 13) (cv := 14) o0 k1 b8 w13 b13 w14
    (by omega) (nl 14 (by omega)) (by omega)
  have o1 := om0 A a (by omega) (by omega) (nl a (by omega)) hA
  have ba : L[a + 0]? = some 0x2C#8 := win_byte_th h1 0 (b := 0x2C#8) rfl
  have ba1 : L[a + 1]? = some 0x22#8 := win_byte_th h1 1 (b := 0x22#8) rfl
  have ba14 : L[a + 14]? = some 0x3A#8 := win_byte_th h1 14 (b := 0x3A#8) rfl
  have ba15 : L[a + 15]? = some 0x5B#8 := win_byte_th h1 15 (b := 0x5B#8) rfl
  rw [Nat.add_zero] at ba
  have o2 := oconta_comma_pj o1 (ws_lit_th ba (by decide) rfl) ba (ws_lit_th ba1 (by decide) rfl) (by omega)
    (nl (a + 1) (by omega))
  have k2 : parseStringRest (line (L.drop (a + 1 + 1))) = some ("levelParams", line (L.drop (a + 14))) :=
    key_lit_th sb_lps_th ue_lps_th
      (win_sub h1 2 ([108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 14) (by omega))
  obtain ⟨om1, -⟩ := omem_key_pj (k := "levelParams") (c := a + 1) (e := a + 14) (c2 := a + 14) (cv := a + 15)
    o2 k2 ba1 (ws_lit_th ba14 (by decide) rfl) ba14 (ws_lit_th ba15 (by decide) rfl) (by omega)
    (nl (a + 15) (by omega)) (by omega)
  have o3 := om1 P b (by omega) (by omega) (nl b (by omega)) hP
  have bb : L[b + 0]? = some 0x2C#8 := win_byte_th h2 0 (b := 0x2C#8) rfl
  have bb1 : L[b + 1]? = some 0x22#8 := win_byte_th h2 1 (b := 0x22#8) rfl
  have bb7 : L[b + 7]? = some 0x3A#8 := win_byte_th h2 7 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bb
  have o4 := oconta_comma_pj o3 (ws_lit_th bb (by decide) rfl) bb (ws_lit_th bb1 (by decide) rfl) (by omega)
    (nl (b + 1) (by omega))
  have k3 : parseStringRest (line (L.drop (b + 1 + 1))) = some ("name", line (L.drop (b + 7))) :=
    key_lit_th sb_name_th ue_name_th (win_sub h2 2 ([110, 97, 109, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (b + 7) (by omega))
  obtain ⟨om2, -⟩ := omem_key_pj (k := "name") (c := b + 1) (e := b + 7) (c2 := b + 7) (cv := b + 8)
    o4 k3 bb1 (ws_lit_th bb7 (by decide) rfl) bb7 hNs (by omega) (nl (b + 8) (by omega)) (by omega)
  have o5 := om2 (.num (N : Int)) c (by omega) (by omega) (nl c (by omega)) hN
  have bc : L[c + 0]? = some 0x2C#8 := win_byte_th h3 0 (b := 0x2C#8) rfl
  have bc1 : L[c + 1]? = some 0x22#8 := win_byte_th h3 1 (b := 0x22#8) rfl
  have bc7 : L[c + 7]? = some 0x3A#8 := win_byte_th h3 7 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bc
  have o6 := oconta_comma_pj o5 (ws_lit_th bc (by decide) rfl) bc (ws_lit_th bc1 (by decide) rfl) (by omega)
    (nl (c + 1) (by omega))
  have k4 : parseStringRest (line (L.drop (c + 1 + 1))) = some ("type", line (L.drop (c + 7))) :=
    key_lit_th sb_type_th ue_type_th (win_sub h3 2 ([116, 121, 112, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (c + 7) (by omega))
  obtain ⟨om3, -⟩ := omem_key_pj (k := "type") (c := c + 1) (e := c + 7) (c2 := c + 7) (cv := c + 8)
    o6 k4 bc1 (ws_lit_th bc7 (by decide) rfl) bc7 hTs (by omega) (nl (c + 8) (by omega)) (by omega)
  have o7 := om3 (.num (T : Int)) d (by omega) (by omega) (nl d (by omega)) hT
  have bd : L[d + 0]? = some 0x2C#8 := win_byte_th h4 0 (b := 0x2C#8) rfl
  have bd1 : L[d + 1]? = some 0x22#8 := win_byte_th h4 1 (b := 0x22#8) rfl
  have bd8 : L[d + 8]? = some 0x3A#8 := win_byte_th h4 8 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bd
  have o8 := oconta_comma_pj o7 (ws_lit_th bd (by decide) rfl) bd (ws_lit_th bd1 (by decide) rfl) (by omega)
    (nl (d + 1) (by omega))
  have k5 : parseStringRest (line (L.drop (d + 1 + 1))) = some ("value", line (L.drop (d + 8))) :=
    key_lit_th sb_value_th ue_value_th (win_sub h4 2 ([118, 97, 108, 117, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (d + 8) (by omega))
  obtain ⟨om4, -⟩ := omem_key_pj (k := "value") (c := d + 1) (e := d + 8) (c2 := d + 8) (cv := d + 9)
    o8 k5 bd1 (ws_lit_th bd8 (by decide) rfl) bd8 hVs (by omega) (nl (d + 9) (by omega)) (by omega)
  have o9 := om4 (.num (V : Int)) e (by omega) (by omega) hnl hV
  have pv := oconta_close_pj o9 (ws_lit_th be (by decide) rfl) be hn1
  have s1 := m0 _ (e + 1) (by omega) (by omega) hn1 pv
  refine ⟨?_, ws_lit_th be1 (by decide) rfl, hn1, hlen⟩
  simpa using s1

omit [XHost] in
/-- The line `{"thm":{"all":[..],"levelParams":[ps],"name":N,"type":T,"value":V}}` decodes to the theorem
`N` with the level parameters `ps`, the type `T` and the value `V`, with no index key. -/
theorem tthm_dec_th (N T V : Nat) (as ps : List Nat) :
    decodeLineMembers [("thm", .obj [("all", .arr (as.map NatList.numJ)), ("levelParams", .arr (ps.map NatList.numJ)),
        ("name", .num (N : Int)), ("type", .num (T : Int)), ("value", .num (V : Int))])] none .absent =
      .ok (none, .decl (.thm ⟨N, ps, T⟩ V)) := by
  have e1 : Key.ofString "thm" = .kThm := by decide +kernel
  have e2 : Key.ofString "all" = .kAll := by decide +kernel
  have e3 : Key.ofString "levelParams" = .kLevelParams := by decide +kernel
  have e4 : Key.ofString "name" = .kName := by decide +kernel
  have e5 : Key.ofString "type" = .kType := by decide +kernel
  have e6 : Key.ofString "value" = .kValue := by decide +kernel
  have hl1 := natList_numJ_th as
  have hl2 := natList_numJ_th ps
  simp [decodeLineMembers, decodeLineMember, e1, decodeThm, decodeObject, decodeMembers, thmFields, cvFields,
    e2, e3, e4, e5, e6, Json.nat?, hl1, hl2, LinePayload.isAbsent, Field.of, Field.check]
  have h3 : ((31 : UInt32) &&& 30) = 30 := by decide
  simp only [bind, Except.bind]
  rw [ite_eq_left h3]

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
