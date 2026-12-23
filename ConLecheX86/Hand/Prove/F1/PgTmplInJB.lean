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
theorem nolf_le_ti {L : List (BitVec 8)} {M N : Nat} (h : M ≤ N) (hN : 0x0A#8 ∉ L.take N) :
    0x0A#8 ∉ L.take M := by
  intro hm
  apply hN
  have e : L.take M = (L.take N).take M := by rw [List.take_take, Nat.min_eq_left h]
  rw [e] at hm
  exact List.mem_of_mem_take hm

omit [XHost] in
/-- A byte of a window. -/
theorem win_byte_ti {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (hw : Win (bytesU L) o c) (j : Nat)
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
theorem key_lit_ti {L : List (BitVec 8)} {a e : Nat} {P : List UInt8} {s : String}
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
theorem ws_lit_ti {L : List (BitVec 8)} {a : Nat} {b : BitVec 8} (hb : L[a]? = some b) (hne : b ≠ 0x0A#8)
    (hws : ConLeche.Json.isWs (UInt8.ofBitVec b) = false) : skipWs (line (L.drop a)) = line (L.drop a) := by
  rw [line_cons_pj hb hne]
  simp [ConLeche.Json.skipWs, hws]

/-! ## The keys -/

omit [XHost] in
theorem sb_in_ti : ConLeche.Json.strBody ([105, 110] ++ [34]) = some ([105, 110], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_in_ti : ConLeche.Json.unescape [105, 110] = some "in" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_str_ti : ConLeche.Json.strBody ([115, 116, 114] ++ [34]) = some ([115, 116, 114], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_str_ti : ConLeche.Json.unescape [115, 116, 114] = some "str" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl
omit [XHost] in
theorem sb_pre_ti : ConLeche.Json.strBody ([112, 114, 101] ++ [34]) = some ([112, 114, 101], []) := by
  simp [ConLeche.Json.strBody]
omit [XHost] in
theorem ue_pre_ti : ConLeche.Json.unescape [112, 114, 101] = some "pre" :=
  ConLeche.Frontend.unescape_plain (by simp) (by decide) rfl

/-! ## The line -/

/-- **The line `{"in":I,"str":{"pre":P,"str":"S"}}`**, read from the windows of its fixed bytes and the values of
its two numbers and its string: con-leche's line after its two members, at the line's last `}` at `c + 1`. -/
theorem tin_json_j {L : List (BitVec 8)} {I P a b c : Nat} {S : String} (hL : LineAt L)
    (h0 : Win (bytesU L) 0 [123, 34, 105, 110, 34, 58]) (ha6 : 6 < a)
    (hI : parseValue (line (L.drop 6)) = some (.num (I : Int), line (L.drop a)))
    (hIs : skipWs (line (L.drop 6)) = line (L.drop 6))
    (h1 : Win (bytesU L) a [44, 34, 115, 116, 114, 34, 58, 123])
    (h2 : Win (bytesU L) (a + 8) [34, 112, 114, 101, 34, 58]) (hab : a + 14 < b)
    (hP : parseValue (line (L.drop (a + 14))) = some (.num (P : Int), line (L.drop b)))
    (hPs : skipWs (line (L.drop (a + 14))) = line (L.drop (a + 14)))
    (h3 : Win (bytesU L) b [44, 34, 115, 116, 114, 34, 58]) (hq : L[b + 7]? = some 0x22#8) (hbc : b + 7 < c)
    (hS : parseValue (line (L.drop (b + 7))) = some (.str S, line (L.drop c)))
    (h4 : Win (bytesU L) c [125, 125]) (hnl : 0x0A#8 ∉ L.take c) :
    LContA L [("in", .num (I : Int)), ("str", .obj [("pre", .num (P : Int)), ("str", .str S)])] (c + 1) ∧
      0x0A#8 ∉ L.take (c + 2) ∧ c + 2 < L.length ∧ skipWs (line (L.drop (c + 1))) = line (L.drop (c + 1)) := by
  have hc0 : L[c + 0]? = some 0x7D#8 := win_byte_ti h4 0 (b := 0x7D#8) rfl
  have hc1 : L[c + 1]? = some 0x7D#8 := win_byte_ti h4 1 (b := 0x7D#8) rfl
  rw [Nat.add_zero] at hc0
  have hn1 : 0x0A#8 ∉ L.take (c + 1) := nolf_succ_pj hnl hc0 (by decide)
  have hn2 : 0x0A#8 ∉ L.take (c + 2) := nolf_succ_pj hn1 hc1 (by decide)
  have hlen : c + 2 < L.length := lt_of_nolf_r3 hL hn2
  have nl : ∀ j, j ≤ c → 0x0A#8 ∉ L.take j := fun j hj => nolf_le_ti hj hnl
  have b0 : L[0 + 0]? = some 0x7B#8 := win_byte_ti h0 0 (b := 0x7B#8) rfl
  have b1 : L[0 + 1]? = some 0x22#8 := win_byte_ti h0 1 (b := 0x22#8) rfl
  have b5 : L[0 + 5]? = some 0x3A#8 := win_byte_ti h0 5 (b := 0x3A#8) rfl
  simp only [Nat.zero_add] at b0 b1 b5
  have w0 : skipWs (line (L.drop 0)) = line (L.drop 0) := ws_lit_ti b0 (by decide) rfl
  rw [List.drop_zero] at w0
  have w1 : skipWs (line (L.drop 1)) = line (L.drop 1) := ws_lit_ti b1 (by decide) rfl
  have w5 : skipWs (line (L.drop 5)) = line (L.drop 5) := ws_lit_ti b5 (by decide) rfl
  have k0 : parseStringRest (line (L.drop (1 + 1))) = some ("in", line (L.drop 5)) :=
    key_lit_ti sb_in_ti ue_in_ti (win_sub h0 2 ([105, 110] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl 5 (by omega))
  have s0 : LCont L [] 1 := lcont_open_pj (c0 := 0) (by rw [List.drop_zero]; exact w0) b0 w1 (by omega) (nl 1 (by omega))
  obtain ⟨m0, -⟩ := lmem_key_pj (k := "in") (c := 1) (e := 5) (c2 := 5) (cv := 6) s0 k0 b1 w5 b5 hIs (by omega)
    (nl 6 (by omega)) (by omega)
  have s1 := m0 (.num (I : Int)) a (by omega) (by omega) (nl a (by omega)) hI
  have ba : L[a + 0]? = some 0x2C#8 := win_byte_ti h1 0 (b := 0x2C#8) rfl
  have ba1 : L[a + 1]? = some 0x22#8 := win_byte_ti h1 1 (b := 0x22#8) rfl
  have ba6 : L[a + 6]? = some 0x3A#8 := win_byte_ti h1 6 (b := 0x3A#8) rfl
  have ba7 : L[a + 7]? = some 0x7B#8 := win_byte_ti h1 7 (b := 0x7B#8) rfl
  rw [Nat.add_zero] at ba
  have s2 := lconta_comma_pj s1 (ws_lit_ti ba (by decide) rfl) ba (ws_lit_ti ba1 (by decide) rfl) (by omega)
    (nl (a + 1) (by omega))
  have k1 : parseStringRest (line (L.drop (a + 1 + 1))) = some ("str", line (L.drop (a + 6))) :=
    key_lit_ti sb_str_ti ue_str_ti (win_sub h1 2 ([115, 116, 114] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 6) (by omega))
  obtain ⟨m1, -⟩ := lmem_key_pj (k := "str") (c := a + 1) (e := a + 6) (c2 := a + 6) (cv := a + 7) s2 k1 ba1
    (ws_lit_ti ba6 (by decide) rfl) ba6 (ws_lit_ti ba7 (by decide) rfl) (by omega) (nl (a + 7) (by omega))
    (by omega)
  have bp0 : L[a + 8 + 0]? = some 0x22#8 := win_byte_ti h2 0 (b := 0x22#8) rfl
  have bp5 : L[a + 8 + 5]? = some 0x3A#8 := win_byte_ti h2 5 (b := 0x3A#8) rfl
  rw [Nat.add_zero] at bp0
  have o0 : OCont L (a + 7) [] (a + 8) := ocont_open_pj ba7 (ws_lit_ti bp0 (by decide) rfl)
  have k2 : parseStringRest (line (L.drop (a + 8 + 1))) = some ("pre", line (L.drop (a + 8 + 5))) :=
    key_lit_ti sb_pre_ti ue_pre_ti (win_sub h2 1 ([112, 114, 101] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (a + 8 + 5) (by omega))
  obtain ⟨om0, -⟩ := omem_key_pj (k := "pre") (c := a + 8) (e := a + 8 + 5) (c2 := a + 8 + 5) (cv := a + 14) o0
    k2 bp0 (ws_lit_ti bp5 (by decide) rfl) bp5 hPs (by omega) (nl (a + 14) (by omega)) (by omega)
  have o1 := om0 (.num (P : Int)) b (by omega) (by omega) (nl b (by omega)) hP
  have bb : L[b + 0]? = some 0x2C#8 := win_byte_ti h3 0 (b := 0x2C#8) rfl
  have bb1 : L[b + 1]? = some 0x22#8 := win_byte_ti h3 1 (b := 0x22#8) rfl
  have bb6 : L[b + 6]? = some 0x3A#8 := win_byte_ti h3 6 (b := 0x3A#8) rfl
  have bb7 : L[b + 7]? = some 0x22#8 := hq
  rw [Nat.add_zero] at bb
  have o2 := oconta_comma_pj o1 (ws_lit_ti bb (by decide) rfl) bb (ws_lit_ti bb1 (by decide) rfl) (by omega)
    (nl (b + 1) (by omega))
  have k3 : parseStringRest (line (L.drop (b + 1 + 1))) = some ("str", line (L.drop (b + 6))) :=
    key_lit_ti sb_str_ti ue_str_ti (win_sub h3 2 ([115, 116, 114] ++ [34]) (by decide) (by decide))
      (by simp only [List.length_cons, List.length_nil]) (by omega) (nl (b + 6) (by omega))
  obtain ⟨om1, -⟩ := omem_key_pj (k := "str") (c := b + 1) (e := b + 6) (c2 := b + 6) (cv := b + 7) o2 k3 bb1
    (ws_lit_ti bb6 (by decide) rfl) bb6 (ws_lit_ti bb7 (by decide) rfl) (by omega) (nl (b + 7) (by omega))
    (by omega)
  have o3 := om1 (.str S) c (by omega) (by omega) hnl hS
  have pv := oconta_close_pj o3 (ws_lit_ti hc0 (by decide) rfl) hc0 hn1
  have s3 := m1 _ (c + 1) (by omega) (by omega) hn1 pv
  refine ⟨?_, hn2, hlen, ws_lit_ti hc1 (by decide) rfl⟩
  simpa using s3

omit [XHost] in
/-- The line `{"in":I,"str":{"pre":P,"str":"S"}}` decodes to the name `str P S` at index `I`. -/
theorem tin_dec_j (I P : Nat) (S : String) :
    decodeLineMembers [("in", .num (I : Int)), ("str", .obj [("pre", .num (P : Int)), ("str", .str S)])]
      none .absent = .ok (some (.in, I), .name (.str P S)) := by
  have e1 : Key.ofString "in" = .kIn := by decide +kernel
  have e2 : Key.ofString "str" = .kStr := by decide +kernel
  have e3 : Key.ofString "pre" = .kPre := by decide +kernel
  have h3 : ((3 : UInt32) &&& 3) = 3 := by decide
  simp [decodeLineMembers, decodeLineMember, e1, e2, decodeStrName, decodeObject, decodeMembers, strNameFields,
    e3, Json.nat?, Json.str?, LinePayload.isAbsent, Field.of]
  simp only [bind, Except.bind]
  rw [ite_eq_left h3]

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
