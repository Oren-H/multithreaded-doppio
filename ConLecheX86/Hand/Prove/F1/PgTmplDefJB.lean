import ConLecheX86.Hand.Prove.F1.PgTmplThmJB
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

/-! ## The keys -/

omit [XHost] in
theorem sb_def_td : ConLeche.Json.strBody ([100, 101, 102] ++ [34]) = some ([100, 101, 102], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_def_td : ConLeche.Json.unescape [100, 101, 102] = some "def" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_hints_td : ConLeche.Json.strBody ([104, 105, 110, 116, 115] ++ [34]) =
    some ([104, 105, 110, 116, 115], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_hints_td : ConLeche.Json.unescape [104, 105, 110, 116, 115] = some "hints" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_safety_td : ConLeche.Json.strBody ([115, 97, 102, 101, 116, 121] ++ [34]) =
    some ([115, 97, 102, 101, 116, 121], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_safety_td : ConLeche.Json.unescape [115, 97, 102, 101, 116, 121] = some "safety" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_opaque_td : ConLeche.Json.strBody ([111, 112, 97, 113, 117, 101] ++ [34]) =
    some ([111, 112, 97, 113, 117, 101], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_opaque_td : ConLeche.Json.unescape [111, 112, 97, 113, 117, 101] = some "opaque" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_abbrev_td : ConLeche.Json.strBody ([97, 98, 98, 114, 101, 118] ++ [34]) =
    some ([97, 98, 98, 114, 101, 118], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_abbrev_td : ConLeche.Json.unescape [97, 98, 98, 114, 101, 118] = some "abbrev" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_regular_td : ConLeche.Json.strBody ([114, 101, 103, 117, 108, 97, 114] ++ [34]) =
    some ([114, 101, 103, 117, 108, 97, 114], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_regular_td : ConLeche.Json.unescape [114, 101, 103, 117, 108, 97, 114] = some "regular" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl

/-! ## The hints value -/

/-- The string value `"opaque"` at `q`: con-leche's value reader reads it to `q + 8`. -/
theorem hint_opaque_td {L : List (BitVec 8)} {q : Nat}
    (hw : Win (bytesU L) q [34, 111, 112, 97, 113, 117, 101, 34]) (hle : q + 8 ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take (q + 8)) :
    q < q + 8 ∧ parseValue (line (L.drop q)) = some (.str "opaque", line (L.drop (q + 8))) ∧
      skipWs (line (L.drop q)) = line (L.drop q) ∧ (Json.str "opaque").hints? = some .opaque := by
  have bq : L[q + 0]? = some 0x22#8 := win_byte_th hw 0 (b := 0x22#8) rfl
  rw [Nat.add_zero] at bq
  have k : parseStringRest (line (L.drop (q + 1))) = some ("opaque", line (L.drop (q + 8))) :=
    key_lit_th sb_opaque_td ue_opaque_td (win_sub hw 1 ([111, 112, 97, 113, 117, 101] ++ [34]) (by decide)
      (by decide)) (by simp only [List.length_cons, List.length_nil]) hle hnl
  refine ⟨by omega, ?_, ws_lit_th bq (by decide) rfl, rfl⟩
  rw [line_cons_pj bq (by decide), show UInt8.ofBitVec 0x22#8 = 0x22 from rfl, parseValue_str_pj, k]
  rfl

/-- The string value `"abbrev"` at `q`: con-leche's value reader reads it to `q + 8`. -/
theorem hint_abbrev_td {L : List (BitVec 8)} {q : Nat}
    (hw : Win (bytesU L) q [34, 97, 98, 98, 114, 101, 118, 34]) (hle : q + 8 ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take (q + 8)) :
    q < q + 8 ∧ parseValue (line (L.drop q)) = some (.str "abbrev", line (L.drop (q + 8))) ∧
      skipWs (line (L.drop q)) = line (L.drop q) ∧ (Json.str "abbrev").hints? = some .abbrev := by
  have bq : L[q + 0]? = some 0x22#8 := win_byte_th hw 0 (b := 0x22#8) rfl
  rw [Nat.add_zero] at bq
  have k : parseStringRest (line (L.drop (q + 1))) = some ("abbrev", line (L.drop (q + 8))) :=
    key_lit_th sb_abbrev_td ue_abbrev_td (win_sub hw 1 ([97, 98, 98, 114, 101, 118] ++ [34]) (by decide)
      (by decide)) (by simp only [List.length_cons, List.length_nil]) hle hnl
  refine ⟨by omega, ?_, ws_lit_th bq (by decide) rfl, rfl⟩
  rw [line_cons_pj bq (by decide), show UInt8.ofBitVec 0x22#8 = 0x22 from rfl, parseValue_str_pj, k]
  rfl

/-- The object value `{"regular":R}` at `q` (`R` read from `q + 11` to `h`, its `}` at `h`): con-leche's value
reader reads it to `h + 1`. -/
theorem hint_regular_td {L : List (BitVec 8)} {q h R : Nat}
    (hw : Win (bytesU L) q [123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58]) (hqh : q + 11 < h)
    (hR : parseValue (line (L.drop (q + 11))) = some (.num (R : Int), line (L.drop h)))
    (hRs : skipWs (line (L.drop (q + 11))) = line (L.drop (q + 11)))
    (hc : L[h]? = some 0x7D#8) (hnl : 0x0A#8 ∉ L.take (h + 1)) :
    q < h + 1 ∧ parseValue (line (L.drop q)) = some (.obj [("regular", .num (R : Int))], line (L.drop (h + 1))) ∧
      skipWs (line (L.drop q)) = line (L.drop q) ∧
      (Json.obj [("regular", .num (R : Int))]).hints? = some (.regular R) := by
  have hlen : h < L.length := lt_of_getElem_pj hc
  have nl : ∀ j, j ≤ h + 1 → 0x0A#8 ∉ L.take j := fun j hj => nolf_le_th hj hnl
  have b0 : L[q + 0]? = some 0x7B#8 := win_byte_th hw 0 (b := 0x7B#8) rfl
  have b1 : L[q + 1]? = some 0x22#8 := win_byte_th hw 1 (b := 0x22#8) rfl
  have b10 : L[q + 10]? = some 0x3A#8 := win_byte_th hw 10 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at b0
  have o0 : OCont L q [] (q + 1) := ocont_open_pj b0 (ws_lit_th b1 (by decide) rfl)
  have k : parseStringRest (line (L.drop (q + 1 + 1))) = some ("regular", line (L.drop (q + 10))) :=
    key_lit_th sb_regular_td ue_regular_td
      (win_sub hw 2 ([114, 101, 103, 117, 108, 97, 114] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (q + 10) (by omega))
  obtain ⟨om, -⟩ := omem_key_pj (k := "regular") (c := q + 1) (e := q + 10) (c2 := q + 10) (cv := q + 11)
    o0 k b1 (ws_lit_th b10 (by decide) rfl) b10 hRs (by omega) (nl (q + 11) (by omega)) (by omega)
  have o1 := om (.num (R : Int)) h (by omega) (by omega) (nl h (by omega)) hR
  have pv := oconta_close_pj o1 (ws_lit_th hc (by decide) rfl) hc hnl
  have ek : Key.ofString "regular" = .kRegular := by decide +kernel
  refine ⟨by omega, pv, ws_lit_th b0 (by decide) rfl, ?_⟩
  simp [Json.hints?, ek, Json.nat?]

/-! ## The line -/

/-- **The line `{"def":{"all":A,"hints":H,"levelParams":P,"name":N,"safety":"S","type":T,"value":V}}`**, read
from the windows of its fixed bytes and the values of its members: con-leche's line after its one member, at the
line's last `}` at `g + 1`. -/
theorem tdef_json_td {L : List (BitVec 8)} {N T V : Nat} {A H P : Json} {S : String} {a b0 b c d e g : Nat}
    (h0 : Win (bytesU L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91])
    (ha : 14 < a)
    (hA : parseValue (line (L.drop 14)) = some (A, line (L.drop a)))
    (h1 : Win (bytesU L) a [44, 34, 104, 105, 110, 116, 115, 34, 58]) (hab0 : a + 9 < b0)
    (hH : parseValue (line (L.drop (a + 9))) = some (H, line (L.drop b0)))
    (hHs : skipWs (line (L.drop (a + 9))) = line (L.drop (a + 9)))
    (h2 : Win (bytesU L) b0 [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hb0b : b0 + 15 < b)
    (hP : parseValue (line (L.drop (b0 + 15))) = some (P, line (L.drop b)))
    (h3 : Win (bytesU L) b [44, 34, 110, 97, 109, 101, 34, 58]) (hbc : b + 8 < c)
    (hN : parseValue (line (L.drop (b + 8))) = some (.num (N : Int), line (L.drop c)))
    (hNs : skipWs (line (L.drop (b + 8))) = line (L.drop (b + 8)))
    (h4 : Win (bytesU L) c [44, 34, 115, 97, 102, 101, 116, 121, 34, 58]) (hq : L[c + 10]? = some 0x22#8)
    (hcd : c + 10 < d)
    (hS : parseValue (line (L.drop (c + 10))) = some (.str S, line (L.drop d)))
    (h5 : Win (bytesU L) d [44, 34, 116, 121, 112, 101, 34, 58]) (hde : d + 8 < e)
    (hT : parseValue (line (L.drop (d + 8))) = some (.num (T : Int), line (L.drop e)))
    (hTs : skipWs (line (L.drop (d + 8))) = line (L.drop (d + 8)))
    (h6 : Win (bytesU L) e [44, 34, 118, 97, 108, 117, 101, 34, 58]) (heg : e + 9 < g)
    (hV : parseValue (line (L.drop (e + 9))) = some (.num (V : Int), line (L.drop g)))
    (hVs : skipWs (line (L.drop (e + 9))) = line (L.drop (e + 9)))
    (h7 : Win (bytesU L) g [125, 125]) (hnl : 0x0A#8 ∉ L.take g) :
    LContA L [("def", .obj [("all", A), ("hints", H), ("levelParams", P), ("name", .num (N : Int)),
        ("safety", .str S), ("type", .num (T : Int)), ("value", .num (V : Int))])] (g + 1) ∧
      skipWs (line (L.drop (g + 1))) = line (L.drop (g + 1)) ∧ 0x0A#8 ∉ L.take (g + 1) ∧ g + 1 < L.length := by
  have bg : L[g + 0]? = some 0x7D#8 := win_byte_th h7 0 (b := 0x7D#8) rfl
  have bg1 : L[g + 1]? = some 0x7D#8 := win_byte_th h7 1 (b := 0x7D#8) rfl
  rw [Nat.add_zero] at bg
  have hn1 : 0x0A#8 ∉ L.take (g + 1) := nolf_succ_pj hnl bg (by decide)
  have hlen : g + 1 < L.length := lt_of_getElem_pj bg1
  have nl : ∀ j, j ≤ g + 1 → 0x0A#8 ∉ L.take j := fun j hj => nolf_le_th hj hn1
  have y0 : L[0 + 0]? = some 0x7B#8 := win_byte_th h0 0 (b := 0x7B#8) rfl
  have y1 : L[0 + 1]? = some 0x22#8 := win_byte_th h0 1 (b := 0x22#8) rfl
  have y6 : L[0 + 6]? = some 0x3A#8 := win_byte_th h0 6 (b := 0x3A#8) rfl
  have y7 : L[0 + 7]? = some 0x7B#8 := win_byte_th h0 7 (b := 0x7B#8) rfl
  have y8 : L[0 + 8]? = some 0x22#8 := win_byte_th h0 8 (b := 0x22#8) rfl
  have y13 : L[0 + 13]? = some 0x3A#8 := win_byte_th h0 13 (b := 0x3A#8) rfl
  have y14 : L[0 + 14]? = some 0x5B#8 := win_byte_th h0 14 (b := 0x5B#8) rfl
  simp only [Nat.zero_add] at y0 y1 y6 y7 y8 y13 y14
  have w0 : skipWs (line (L.drop 0)) = line (L.drop 0) := ws_lit_th y0 (by decide) rfl
  have w1 : skipWs (line (L.drop 1)) = line (L.drop 1) := ws_lit_th y1 (by decide) rfl
  have w6 : skipWs (line (L.drop 6)) = line (L.drop 6) := ws_lit_th y6 (by decide) rfl
  have w7 : skipWs (line (L.drop 7)) = line (L.drop 7) := ws_lit_th y7 (by decide) rfl
  have w8 : skipWs (line (L.drop 8)) = line (L.drop 8) := ws_lit_th y8 (by decide) rfl
  have w13 : skipWs (line (L.drop 13)) = line (L.drop 13) := ws_lit_th y13 (by decide) rfl
  have w14 : skipWs (line (L.drop 14)) = line (L.drop 14) := ws_lit_th y14 (by decide) rfl
  rw [List.drop_zero] at w0
  have k0 : parseStringRest (line (L.drop (1 + 1))) = some ("def", line (L.drop 6)) :=
    key_lit_th sb_def_td ue_def_td (win_sub h0 2 ([100, 101, 102] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 6 (by omega))
  have s0 : LCont L [] 1 :=
    lcont_open_pj (c0 := 0) (by rw [List.drop_zero]; exact w0) y0 w1 (by omega) (nl 1 (by omega))
  obtain ⟨m0, -⟩ := lmem_key_pj (k := "def") (c := 1) (e := 6) (c2 := 6) (cv := 7) s0 k0 y1 w6 y6 w7 (by omega)
    (nl 7 (by omega)) (by omega)
  have o0 : OCont L 7 [] 8 := ocont_open_pj y7 w8
  have k1 : parseStringRest (line (L.drop (8 + 1))) = some ("all", line (L.drop 13)) :=
    key_lit_th sb_all_th ue_all_th (win_sub h0 9 ([97, 108, 108] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 13 (by omega))
  obtain ⟨om0, -⟩ := omem_key_pj (k := "all") (c := 8) (e := 13) (c2 := 13) (cv := 14) o0 k1 y8 w13 y13 w14
    (by omega) (nl 14 (by omega)) (by omega)
  have o1 := om0 A a (by omega) (by omega) (nl a (by omega)) hA
  have ba : L[a + 0]? = some 0x2C#8 := win_byte_th h1 0 (b := 0x2C#8) rfl
  have ba1 : L[a + 1]? = some 0x22#8 := win_byte_th h1 1 (b := 0x22#8) rfl
  have ba8 : L[a + 8]? = some 0x3A#8 := win_byte_th h1 8 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at ba
  have o2 := oconta_comma_pj o1 (ws_lit_th ba (by decide) rfl) ba (ws_lit_th ba1 (by decide) rfl) (by omega)
    (nl (a + 1) (by omega))
  have k2 : parseStringRest (line (L.drop (a + 1 + 1))) = some ("hints", line (L.drop (a + 8))) :=
    key_lit_th sb_hints_td ue_hints_td (win_sub h1 2 ([104, 105, 110, 116, 115] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 8) (by omega))
  obtain ⟨om1, -⟩ := omem_key_pj (k := "hints") (c := a + 1) (e := a + 8) (c2 := a + 8) (cv := a + 9)
    o2 k2 ba1 (ws_lit_th ba8 (by decide) rfl) ba8 hHs (by omega) (nl (a + 9) (by omega)) (by omega)
  have o3 := om1 H b0 (by omega) (by omega) (nl b0 (by omega)) hH
  have bp : L[b0 + 0]? = some 0x2C#8 := win_byte_th h2 0 (b := 0x2C#8) rfl
  have bp1 : L[b0 + 1]? = some 0x22#8 := win_byte_th h2 1 (b := 0x22#8) rfl
  have bp14 : L[b0 + 14]? = some 0x3A#8 := win_byte_th h2 14 (b := 0x3A#8) rfl
  have bp15 : L[b0 + 15]? = some 0x5B#8 := win_byte_th h2 15 (b := 0x5B#8) rfl
  rw [Nat.add_zero] at bp
  have o4 := oconta_comma_pj o3 (ws_lit_th bp (by decide) rfl) bp (ws_lit_th bp1 (by decide) rfl) (by omega)
    (nl (b0 + 1) (by omega))
  have k3 : parseStringRest (line (L.drop (b0 + 1 + 1))) = some ("levelParams", line (L.drop (b0 + 14))) :=
    key_lit_th sb_lps_th ue_lps_th
      (win_sub h2 2 ([108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (b0 + 14) (by omega))
  obtain ⟨om2, -⟩ := omem_key_pj (k := "levelParams") (c := b0 + 1) (e := b0 + 14) (c2 := b0 + 14)
    (cv := b0 + 15) o4 k3 bp1 (ws_lit_th bp14 (by decide) rfl) bp14 (ws_lit_th bp15 (by decide) rfl) (by omega)
    (nl (b0 + 15) (by omega)) (by omega)
  have o5 := om2 P b (by omega) (by omega) (nl b (by omega)) hP
  have bb : L[b + 0]? = some 0x2C#8 := win_byte_th h3 0 (b := 0x2C#8) rfl
  have bb1 : L[b + 1]? = some 0x22#8 := win_byte_th h3 1 (b := 0x22#8) rfl
  have bb7 : L[b + 7]? = some 0x3A#8 := win_byte_th h3 7 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bb
  have o6 := oconta_comma_pj o5 (ws_lit_th bb (by decide) rfl) bb (ws_lit_th bb1 (by decide) rfl) (by omega)
    (nl (b + 1) (by omega))
  have k4 : parseStringRest (line (L.drop (b + 1 + 1))) = some ("name", line (L.drop (b + 7))) :=
    key_lit_th sb_name_th ue_name_th (win_sub h3 2 ([110, 97, 109, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (b + 7) (by omega))
  obtain ⟨om3, -⟩ := omem_key_pj (k := "name") (c := b + 1) (e := b + 7) (c2 := b + 7) (cv := b + 8)
    o6 k4 bb1 (ws_lit_th bb7 (by decide) rfl) bb7 hNs (by omega) (nl (b + 8) (by omega)) (by omega)
  have o7 := om3 (.num (N : Int)) c (by omega) (by omega) (nl c (by omega)) hN
  have bc : L[c + 0]? = some 0x2C#8 := win_byte_th h4 0 (b := 0x2C#8) rfl
  have bc1 : L[c + 1]? = some 0x22#8 := win_byte_th h4 1 (b := 0x22#8) rfl
  have bc9 : L[c + 9]? = some 0x3A#8 := win_byte_th h4 9 (b := 0x3A#8) rfl
  have bc10 : L[c + 10]? = some 0x22#8 := hq
  rw [Nat.add_zero] at bc
  have o8 := oconta_comma_pj o7 (ws_lit_th bc (by decide) rfl) bc (ws_lit_th bc1 (by decide) rfl) (by omega)
    (nl (c + 1) (by omega))
  have k5 : parseStringRest (line (L.drop (c + 1 + 1))) = some ("safety", line (L.drop (c + 9))) :=
    key_lit_th sb_safety_td ue_safety_td
      (win_sub h4 2 ([115, 97, 102, 101, 116, 121] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (c + 9) (by omega))
  obtain ⟨om4, -⟩ := omem_key_pj (k := "safety") (c := c + 1) (e := c + 9) (c2 := c + 9) (cv := c + 10)
    o8 k5 bc1 (ws_lit_th bc9 (by decide) rfl) bc9 (ws_lit_th bc10 (by decide) rfl) (by omega)
    (nl (c + 10) (by omega)) (by omega)
  have o9 := om4 (.str S) d (by omega) (by omega) (nl d (by omega)) hS
  have bd : L[d + 0]? = some 0x2C#8 := win_byte_th h5 0 (b := 0x2C#8) rfl
  have bd1 : L[d + 1]? = some 0x22#8 := win_byte_th h5 1 (b := 0x22#8) rfl
  have bd7 : L[d + 7]? = some 0x3A#8 := win_byte_th h5 7 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bd
  have o10 := oconta_comma_pj o9 (ws_lit_th bd (by decide) rfl) bd (ws_lit_th bd1 (by decide) rfl) (by omega)
    (nl (d + 1) (by omega))
  have k6 : parseStringRest (line (L.drop (d + 1 + 1))) = some ("type", line (L.drop (d + 7))) :=
    key_lit_th sb_type_th ue_type_th (win_sub h5 2 ([116, 121, 112, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (d + 7) (by omega))
  obtain ⟨om5, -⟩ := omem_key_pj (k := "type") (c := d + 1) (e := d + 7) (c2 := d + 7) (cv := d + 8)
    o10 k6 bd1 (ws_lit_th bd7 (by decide) rfl) bd7 hTs (by omega) (nl (d + 8) (by omega)) (by omega)
  have o11 := om5 (.num (T : Int)) e (by omega) (by omega) (nl e (by omega)) hT
  have be : L[e + 0]? = some 0x2C#8 := win_byte_th h6 0 (b := 0x2C#8) rfl
  have be1 : L[e + 1]? = some 0x22#8 := win_byte_th h6 1 (b := 0x22#8) rfl
  have be8 : L[e + 8]? = some 0x3A#8 := win_byte_th h6 8 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at be
  have o12 := oconta_comma_pj o11 (ws_lit_th be (by decide) rfl) be (ws_lit_th be1 (by decide) rfl) (by omega)
    (nl (e + 1) (by omega))
  have k7 : parseStringRest (line (L.drop (e + 1 + 1))) = some ("value", line (L.drop (e + 8))) :=
    key_lit_th sb_value_th ue_value_th (win_sub h6 2 ([118, 97, 108, 117, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (e + 8) (by omega))
  obtain ⟨om6, -⟩ := omem_key_pj (k := "value") (c := e + 1) (e := e + 8) (c2 := e + 8) (cv := e + 9)
    o12 k7 be1 (ws_lit_th be8 (by decide) rfl) be8 hVs (by omega) (nl (e + 9) (by omega)) (by omega)
  have o13 := om6 (.num (V : Int)) g (by omega) (by omega) hnl hV
  have pv := oconta_close_pj o13 (ws_lit_th bg (by decide) rfl) bg hn1
  have s1 := m0 _ (g + 1) (by omega) (by omega) hn1 pv
  refine ⟨?_, ws_lit_th bg1 (by decide) rfl, hn1, hlen⟩
  simpa using s1

omit [XHost] in
/-- The line `{"def":{"all":[..],"hints":H,"levelParams":[ps],"name":N,"safety":"S","type":T,"value":V}}` with
the hint `hr` of `H` decodes to the definition `N` with the level parameters `ps`, the type `T`, the value `V`, the
hint `hr` and the safety `S`, with no index key. -/
theorem tdef_dec_td (N T V : Nat) (as ps : List Nat) (H : Json) (hr : HintsRec) (S : String)
    (hH : H.hints? = some hr) :
    decodeLineMembers [("def", .obj [("all", .arr (as.map NatList.numJ)), ("hints", H),
        ("levelParams", .arr (ps.map NatList.numJ)), ("name", .num (N : Int)), ("safety", .str S),
        ("type", .num (T : Int)), ("value", .num (V : Int))])] none .absent =
      .ok (none, .decl (.defn ⟨N, ps, T⟩ V hr S)) := by
  have e1 : Key.ofString "def" = .kDef := by decide +kernel
  have e2 : Key.ofString "all" = .kAll := by decide +kernel
  have e3 : Key.ofString "hints" = .kHints := by decide +kernel
  have e4 : Key.ofString "levelParams" = .kLevelParams := by decide +kernel
  have e5 : Key.ofString "name" = .kName := by decide +kernel
  have e6 : Key.ofString "safety" = .kSafety := by decide +kernel
  have e7 : Key.ofString "type" = .kType := by decide +kernel
  have e8 : Key.ofString "value" = .kValue := by decide +kernel
  have hl1 := natList_numJ_th as
  have hl2 := natList_numJ_th ps
  simp [decodeLineMembers, decodeLineMember, e1, decodeDef, decodeObject, decodeMembers, defFields, cvFields,
    e2, e3, e4, e5, e6, e7, e8, Json.nat?, Json.str?, hl1, hl2, hH, LinePayload.isAbsent, Field.of, Field.check]
  have h3 : ((127 : UInt32) &&& 124) = 124 := by decide
  simp only [bind, Except.bind]
  rw [ite_eq_left h3]

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
