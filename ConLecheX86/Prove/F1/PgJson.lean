-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F1.PgSpec
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.Lines
import ConLeche.Verify.Scan.Proof.JsonParseCorrect

open Kraken.X64

open ConLeche ConLeche.Frontend
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
open ConLecheX86.Prove.F1 (line bytesU)

namespace ConLecheX86.Prove.F1.PgLine

open ConLecheX86.Prove.F1.PgView

/-- No LF among the first `k` bytes: `line` from `k` on is the line's drop. -/
theorem line_drop_eq_pj {L : List (BitVec 8)} {k : Nat} (hk : k ≤ L.length) (h : 0x0A#8 ∉ L.take k) :
    (line L).drop k = line (L.drop k) := by
  have hne : ∀ j (hj : j < k), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    apply h
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp [List.getElem_take, he]⟩
  have : (bytesU (L.take k)).length = k := by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  rw [ConLecheX86.Prove.F1.line_drop hk hne]
  exact List.drop_left' this

/-- No LF among `a + b` bytes from two runs. -/
theorem nolf_add_pj {L : List (BitVec 8)} {a b : Nat} (ha : 0x0A#8 ∉ L.take a)
    (hb : 0x0A#8 ∉ (L.drop a).take b) : 0x0A#8 ∉ L.take (a + b) := by
  rw [List.take_add, List.mem_append]
  rintro (h | h)
  · exact ha h
  · exact hb h

/-- A value read by `parseValue` consumes at least one byte. -/
theorem parseValue_shorter_pj {l r : List UInt8} {v : Json} (h : parseValue l = some (v, r)) :
    r.length < l.length := by
  obtain ⟨s, hl, hs⟩ := ConLeche.Json.parseValue_sound h
  have := hs.length_pos
  rw [hl, List.length_append]; omega

/-- The first byte of a number is `-` or a digit. -/
theorem numberText_head_pj {s : List UInt8} {n : Int} (h : ConLeche.Json.NumberText s n) :
    ∃ c r, s = c :: r ∧ (c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39)) := by
  cases h with
  | nonneg hi =>
    cases hi with
    | zero => exact ⟨_, _, rfl, Or.inr (by decide)⟩
    | digits h1 h2 _ =>
      refine ⟨_, _, rfl, Or.inr ⟨?_, h2⟩⟩
      exact UInt8.le_trans (by decide) h1
  | neg _ => exact ⟨_, _, rfl, Or.inl rfl⟩

/-- A number read by `parseNumber` is the value `parseValue` reads, and it consumes at least one byte. -/
theorem parseValue_of_number_pj {l r : List UInt8} {n : Int} (h : parseNumber l = some (n, r)) :
    parseValue l = some (.num n, r) ∧ r.length < l.length := by
  obtain ⟨s, hl, hs, -⟩ := ConLeche.Json.parseNumber_sound h
  obtain ⟨c, s', rfl, hc⟩ := numberText_head_pj hs
  subst hl
  refine ⟨?_, by simp; omega⟩
  have h1 : (c == 0x22) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h2 : (c == 0x5B) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h3 : (c == 0x7B) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h4 : (c == 0x6E) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h5 : (c == 0x74) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h6 : (c == 0x66) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  rw [List.cons_append, parseValue.eq_def]
  simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]
  rw [← List.cons_append, h]
  rfl

/-- A byte at `a` that is not a LF heads the line from `a`. -/
theorem line_cons_pj {L : List (BitVec 8)} {a : Nat} {b : BitVec 8} (hb : L[a]? = some b) (hne : b ≠ 0x0A#8) :
    line (L.drop a) = UInt8.ofBitVec b :: line (L.drop (a + 1)) := by
  have ha : a < L.length := by
    rcases Nat.lt_or_ge a L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hb; cases hb
  have hb' : L[a] = b := by rw [List.getElem?_eq_getElem ha] at hb; exact Option.some.inj hb
  rw [ConLecheX86.Prove.F1.line_of_ne ha (by rw [hb']; exact hne), hb']

theorem lt_of_getElem_pj {L : List (BitVec 8)} {a : Nat} {b : BitVec 8} (hb : L[a]? = some b) : a < L.length := by
  rcases Nat.lt_or_ge a L.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at hb; cases hb

/-- One more byte that is not a LF. -/
theorem nolf_succ_pj {L : List (BitVec 8)} {a : Nat} {b : BitVec 8} (ha : 0x0A#8 ∉ L.take a)
    (hb : L[a]? = some b) (hne : b ≠ 0x0A#8) : 0x0A#8 ∉ L.take (a + 1) := by
  rw [List.take_add_one, List.mem_append]
  rintro (h' | h')
  · exact ha h'
  · rw [hb] at h'
    simp at h'
    exact hne h'.symm

/-! ## A. Bridges from the callees' results -/

/-- `ps_skip_ws` called at `a` (its `L` is `L.drop a`) returning: the whitespace step to `a + k`. (Task's statement
with one hypothesis added: `hnl`, no LF before `a`; without it `0x0A#8 ∉ L.take (a + k)` is false.) -/
theorem ws_step_pj {L : List (BitVec 8)} {a : Nat} {p rax rdx : BitVec 64} (ha : a ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take a) (h : SkipWs.WsRes ⟨p, L.drop a⟩ rax rdx) :
    ∃ k, rdx = p + BitVec.ofNat 64 k ∧ a + k < L.length ∧ 0x0A#8 ∉ L.take (a + k) ∧
      skipWs (line (L.drop a)) = line (L.drop (a + k)) ∧ rax = BitVec.ofNat 64 (L[a + k]!).toNat := by
  obtain ⟨k, hk, hdx, hax, hlf, hws⟩ := h
  simp only [List.length_drop] at hk
  refine ⟨k, hdx, by omega, nolf_add_pj hnl hlf, ?_, ?_⟩
  · rw [← hws, line_drop_eq_pj (by simp; omega) hlf, List.drop_drop]
  · rw [hax]
    simp only [List.getElem_drop]
    rw [getElem!_pos L (a + k) (by omega)]

/-- `ps_nat` called at `a` returning: con-leche's value reader reads the number `v` up to `a + n`. -/
theorem nat_step_pj {L : List (BitVec 8)} {a : Nat} {p rax rdx : BitVec 64} (ha : a ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take a) (h : PsNat.NatRes ⟨p, L.drop a⟩ rax rdx) :
    ∃ n v, rdx = p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 v ∧ v < 10 ^ 19 ∧ 0 < n ∧
      a + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + n) ∧
      parseValue (line (L.drop a)) = some (.num (v : Int), line (L.drop (a + n))) := by
  obtain ⟨n, v, hdx, hax, hv, hn, hlf, hpn⟩ := h
  simp only [List.length_drop] at hn
  obtain ⟨hpv, hlt⟩ := parseValue_of_number_pj hpn
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hlt
    · exact h0
  refine ⟨n, v, hdx, hax, hv, hpos, by omega, nolf_add_pj hnl hlf, ?_⟩
  rw [hpv, line_drop_eq_pj (by simp; omega) hlf, List.drop_drop]

/-- No LF among the first `k` bytes: the line is those bytes and the line from `k` on. -/
theorem line_split_pj {L : List (BitVec 8)} {k : Nat} (hk : k ≤ L.length) (h : 0x0A#8 ∉ L.take k) :
    line L = bytesU (L.take k) ++ line (L.drop k) := by
  have hne : ∀ j (hj : j < k), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    apply h
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp [List.getElem_take, he]⟩
  exact ConLecheX86.Prove.F1.line_drop hk hne

theorem ofBitVec_eq_pj {b : BitVec 8} {u : UInt8} (h : UInt8.ofBitVec b = u) : b = u.toBitVec := by
  rw [← h]

/-- A string's value at its quote. -/
theorem parseValue_str_pj (r : List UInt8) :
    parseValue (0x22 :: r) = (parseStringRest r).map fun (s, r) => (.str s, r) := by
  rw [parseValue.eq_def]
  simp

/-- `pi_key` called at the quote `a` returning: the key `String.ofList cs` from `a` to `a + n`, read by
con-leche's string reader after the quote and by its value reader at the quote. -/
theorem key_step_pj {L : List (BitVec 8)} {a : Nat} {x : Key.Args} {rax rdx : BitVec 64}
    (hL : x.L = L.drop a) (ha : a ≤ L.length) (hnl : 0x0A#8 ∉ L.take a) (h : Key.KeyRes x rax rdx) :
    ∃ n cs r, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 r ∧ r < x.m ∧ 2 ≤ n ∧
      a + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + n) ∧ L[a]? = some 0x22#8 ∧
      parseStringRest (line (L.drop (a + 1))) = some (String.ofList cs, line (L.drop (a + n))) ∧
      parseValue (line (L.drop a)) = some (.str (String.ofList cs), line (L.drop (a + n))) ∧
      (∀ c ∈ cs, Key.IsLetter c) ∧ cs.length ≤ 15 ∧ Key.PACK cs = Key.rowPack x.W r := by
  obtain ⟨n, cs, r, hdx, hax, hr, hn, hlf, hst, hlet, hlen, hpk⟩ := h
  rw [hL] at hn hlf hst
  have e := line_split_pj hn hlf
  rw [List.drop_drop] at e
  have hsbl : (bytesU ((L.drop a).take n)).length = n := by
    rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  have hsb0 : (bytesU ((L.drop a).take n))[0]? = (L[a]?).map UInt8.ofBitVec := by
    simp only [bytesU, List.getElem?_map, List.getElem?_take, List.getElem?_drop, Nat.add_zero]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exfalso
      generalize hb : bytesU ((L.drop a).take 0) = sb at hst
      simp [bytesU] at hb
      subst hb
      cases hst
    · simp [h0]
  generalize hb : bytesU ((L.drop a).take n) = sb at hst e hsbl hsb0
  generalize hg : String.ofList cs = str at hst
  cases hst with
  | mk hsc =>
    rename_i body cs'
    simp only [List.length_cons, List.length_append] at hsbl
    simp only [List.cons_append, List.getElem?_cons_zero] at hsb0
    obtain ⟨b, hb1, hb2⟩ := Option.map_eq_some_iff.mp hsb0.symm
    have hb3 : b = 0x22#8 := ofBitVec_eq_pj hb2
    subst hb3
    have hl := line_cons_pj hb1 (by decide)
    rw [show UInt8.ofBitVec 0x22#8 = 0x22 from rfl] at hl
    have hl1 : line (L.drop (a + 1)) = body ++ 0x22 :: line (L.drop (a + n)) := by
      rw [hl] at e
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at e
      exact e.2
    have hps : parseStringRest (line (L.drop (a + 1))) = some (String.ofList cs, line (L.drop (a + n))) := by
      rw [hl1, ConLeche.Json.parseStringRest_complete hsc, hg]
    refine ⟨n, cs, r, hdx, hax, hr, by omega, by simp at hn; omega, nolf_add_pj hnl hlf, hb1, hps, ?_,
      hlet, hlen, hpk⟩
    rw [hl, parseValue_str_pj, hps]
    rfl

/-- `ps_str` called at `a + 1` (the byte after a quote at `a`), its register result only: the string `s`
read up to `a + 1 + n`. -/
theorem str_out_step_pj {L : List (BitVec 8)} {a n : Nat} {s : String} {x : PsStr.StrArgs}
    {rax rdx : BitVec 64} (hL : x.L = L.drop (a + 1)) (ha : a < L.length) (hq : L[a]? = some 0x22#8)
    (hnl : 0x0A#8 ∉ L.take a) (h : PsStr.StrOut x rax rdx n s) :
    rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 s.utf8ByteSize ∧ 0 < n ∧
      a + 1 + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + 1 + n) ∧
      parseStringRest (line (L.drop (a + 1))) = some (s, line (L.drop (a + 1 + n))) ∧
      parseValue (line (L.drop a)) = some (.str s, line (L.drop (a + 1 + n))) := by
  obtain ⟨hps, hn, hlf, hdx, hax⟩ := h
  rw [hL] at hps hn hlf
  have hlt := ConLeche.Json.parseStringRest_length hps
  rw [line_drop_eq_pj hn hlf, List.drop_drop] at hps
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [List.drop_zero] at hlt; omega
    · exact h0
  simp only [List.length_drop] at hn
  refine ⟨hdx, hax, hpos, by omega, nolf_add_pj (nolf_succ_pj hnl hq (by decide)) hlf, hps, ?_⟩
  rw [line_cons_pj hq (by decide), show UInt8.ofBitVec 0x22#8 = 0x22 from rfl, parseValue_str_pj, hps]
  rfl

/-- `pi_bool` called at `a` returning: con-leche's value reader reads the literal `b` up to `a + n`. -/
theorem bool_step_pj {L : List (BitVec 8)} {a : Nat} {p rax rdx : BitVec 64} (ha : a ≤ L.length)
    (hnl : 0x0A#8 ∉ L.take a) (h : BoolRes ⟨p, L.drop a⟩ rax rdx) :
    ∃ n b, rdx = p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 b.toNat ∧ 0 < n ∧ a + n ≤ L.length ∧
      0x0A#8 ∉ L.take (a + n) ∧ parseValue (line (L.drop a)) = some (.bool b, line (L.drop (a + n))) := by
  obtain ⟨n, b, hdx, hax, hn, hlf, hv⟩ := h
  dsimp only at hn hlf hv
  have e := line_split_pj hn hlf
  rw [List.drop_drop] at e
  have hsbl : (bytesU ((L.drop a).take n)).length = n := by
    rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  have hpos : 0 < n := by have := hv.length_pos; omega
  simp only [List.length_drop] at hn
  refine ⟨n, b, hdx, hax, hpos, by omega, nolf_add_pj hnl hlf, ?_⟩
  generalize hb : bytesU ((L.drop a).take n) = sb at hv e
  rw [e]
  generalize hj : (Json.bool b) = jb at hv
  cases hv with
  | true =>
    cases hj
    rw [parseValue.eq_def]
    simp [ConLeche.Json.literal]
  | false =>
    cases hj
    rw [parseValue.eq_def]
    simp [ConLeche.Json.literal]
  | _ => cases hj

/-! ## B. The line object -/

/-- An object's value. -/
theorem parseValue_obj_pj (r : List UInt8) :
    parseValue (0x7B :: r) = (ConLeche.Json.parseObjectRest r).map fun (kvs, r) => (.obj kvs, r) := by
  rw [parseValue.eq_def]
  simp

/-- Members start at a quote: none at a `}`. -/
theorem parseMembers_close_none_pj (r : List UInt8) : parseMembers (0x7D :: r) = none := by
  rw [parseMembers.eq_def]
  simp

/-- `skipWs` of a line that `skipWs` gave is itself. -/
theorem skipWs_skipWs_pj {l m : List UInt8} (h : skipWs l = m) : skipWs m = m := by
  rw [← h]; exact ConLeche.Json.skipWs_of_noWsHead (ConLeche.Json.noWsHead_skipWs _)

/-- The object's `{` at `c1` and the whitespace after it up to `c`, where con-leche's members reader starts. -/
theorem obj_open_pj {L : List (BitVec 8)} {c1 c : Nat} (hb : L[c1]? = some 0x7B#8)
    (h1 : skipWs (line (L.drop (c1 + 1))) = line (L.drop c)) {ws : List (String × Json)} {rest : List UInt8}
    (hm : parseMembers (line (L.drop c)) = some (ws, rest)) :
    parseValue (line (L.drop c1)) = some (.obj ws, rest) := by
  have hno : ∀ r, skipWs (line (L.drop (c1 + 1))) ≠ 0x7D :: r := by
    intro r hr
    rw [h1] at hr
    rw [hr, parseMembers_close_none_pj] at hm
    cases hm
  rw [line_cons_pj hb (by decide), show UInt8.ofBitVec 0x7B#8 = 0x7B from rfl, parseValue_obj_pj,
    ConLeche.Json.parseObjectRest_open hno, h1, hm]
  rfl

/-- A member at the quote `c`: key up to `e`, whitespace, `:` at `c2`, whitespace up to `cv`, the value up to
`ce`: the members reader at `c` is the member and the after-member reader at `ce`. -/
theorem members_key_pj {L : List (BitVec 8)} {k : String} {c e c2 cv ce : Nat} {v : Json}
    {ws : List (String × Json)} {rest : List UInt8}
    (hs : parseStringRest (line (L.drop (c + 1))) = some (k, line (L.drop e)))
    (hq : L[c]? = some 0x22#8) (h1 : skipWs (line (L.drop e)) = line (L.drop c2)) (hcol : L[c2]? = some 0x3A#8)
    (h2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop cv))
    (hv : parseValue (line (L.drop cv)) = some (v, line (L.drop ce)))
    (h : parseAfterMember (line (L.drop ce)) = some (ws, rest)) :
    parseMembers (line (L.drop c)) = some ((k, v) :: ws, rest) := by
  have hcl := line_cons_pj hcol (by decide)
  rw [show UInt8.ofBitVec 0x3A#8 = 0x3A from rfl] at hcl
  have hl1 := ConLeche.Json.parseStringRest_length hs
  have hl2 := ConLeche.Json.skipWs_length (line (L.drop e))
  have hl3 := ConLeche.Json.skipWs_length (line (L.drop (c2 + 1)))
  have hl4 := parseValue_shorter_pj hv
  have hlc := congrArg List.length hcl
  rw [h1] at hl2
  rw [h2] at hl3
  simp only [List.length_cons] at hlc
  rw [line_cons_pj hq (by decide), show UInt8.ofBitVec 0x22#8 = 0x22 from rfl,
    ConLeche.Json.parseMembers_member hs (by rw [h1]; exact hcl) (by rw [h2]; exact hv) (by omega), h]
  rfl

set_option linter.unusedVariables false in
/-- The line's `{` at `c0` (after its leading whitespace) and the whitespace after it up to `c`. -/
theorem lcont_open_pj {L : List (BitVec 8)} {c0 c : Nat} (h0 : skipWs (line L) = line (L.drop c0))
    (hb : L[c0]? = some 0x7B#8) (h1 : skipWs (line (L.drop (c0 + 1))) = line (L.drop c)) (hc : c < L.length)
    (hnl : 0x0A#8 ∉ L.take c) :
    LCont L [] c := by
  intro ws rest hm
  rw [h0, obj_open_pj hb h1 hm]
  rfl

set_option linter.unusedVariables false in
/-- A line member's key (its quote at `c`, read up to `e`), whitespace, `:` at `c2`, whitespace up to `cv`. -/
theorem lmem_key_pj {L : List (BitVec 8)} {kvs : List (String × Json)} {k : String} {c e c2 cv : Nat}
    (hk : LCont L kvs c) (hs : parseStringRest (line (L.drop (c + 1))) = some (k, line (L.drop e)))
    (hq : L[c]? = some 0x22#8) (h1 : skipWs (line (L.drop e)) = line (L.drop c2)) (hcol : L[c2]? = some 0x3A#8)
    (h2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop cv)) (hcv : cv < L.length) (hnl : 0x0A#8 ∉ L.take cv)
    (hle : c < e ∧ e ≤ c2 ∧ c2 < cv) :
    LMem L kvs k cv ∧ skipWs (line (L.drop cv)) = line (L.drop cv) := by
  refine ⟨?_, skipWs_skipWs_pj h2⟩
  intro v ce _ _ _ hv ws rest h
  rw [hk _ _ (members_key_pj hs hq h1 hcol h2 hv h)]
  simp

set_option linter.unusedVariables false in
/-- After a line member: whitespace, `,` at `c1`, whitespace up to `c2`. -/
theorem lconta_comma_pj {L : List (BitVec 8)} {kvs : List (String × Json)} {c c1 c2 : Nat}
    (hk : LContA L kvs c) (h1 : skipWs (line (L.drop c)) = line (L.drop c1))
    (hb : L[c1]? = some 0x2C#8) (h2 : skipWs (line (L.drop (c1 + 1))) = line (L.drop c2)) (hc2 : c2 < L.length)
    (hnl : 0x0A#8 ∉ L.take c2) : LCont L kvs c2 := by
  intro ws rest hm
  have hcm := line_cons_pj hb (by decide)
  rw [show UInt8.ofBitVec 0x2C#8 = 0x2C from rfl] at hcm
  apply hk
  rw [ConLeche.Json.parseAfterMember_comma (by rw [h1]; exact hcm), h2, hm]

/-! ## B. The payload object (its `{` at `c1`) -/

/-- The payload's `{` at `c1` and the whitespace after it up to `c`. -/
theorem ocont_open_pj {L : List (BitVec 8)} {c1 c : Nat} (hb : L[c1]? = some 0x7B#8)
    (h1 : skipWs (line (L.drop (c1 + 1))) = line (L.drop c)) : OCont L c1 [] c := by
  intro ws rest hm
  rw [obj_open_pj hb h1 hm]
  rfl

set_option linter.unusedVariables false in
/-- A payload member's key (its quote at `c`, read up to `e`), whitespace, `:` at `c2`, whitespace up to `cv`. -/
theorem omem_key_pj {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {k : String}
    {c e c2 cv : Nat}
    (hk : OCont L c1 okvs c) (hs : parseStringRest (line (L.drop (c + 1))) = some (k, line (L.drop e)))
    (hq : L[c]? = some 0x22#8) (h1 : skipWs (line (L.drop e)) = line (L.drop c2)) (hcol : L[c2]? = some 0x3A#8)
    (h2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop cv)) (hcv : cv < L.length) (hnl : 0x0A#8 ∉ L.take cv)
    (hle : c < e ∧ e ≤ c2 ∧ c2 < cv) :
    OMem L c1 okvs k cv ∧ skipWs (line (L.drop cv)) = line (L.drop cv) := by
  refine ⟨?_, skipWs_skipWs_pj h2⟩
  intro v ce _ _ _ hv ws rest h
  rw [hk _ _ (members_key_pj hs hq h1 hcol h2 hv h)]
  simp

set_option linter.unusedVariables false in
/-- After a payload member: whitespace, `,` at `c2`, whitespace up to `c3`. -/
theorem oconta_comma_pj {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c c2 c3 : Nat}
    (hk : OContA L c1 okvs c) (h1 : skipWs (line (L.drop c)) = line (L.drop c2))
    (hb : L[c2]? = some 0x2C#8) (h2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop c3)) (hc3 : c3 < L.length)
    (hnl : 0x0A#8 ∉ L.take c3) : OCont L c1 okvs c3 := by
  intro ws rest hm
  have hcm := line_cons_pj hb (by decide)
  rw [show UInt8.ofBitVec 0x2C#8 = 0x2C from rfl] at hcm
  apply hk
  rw [ConLeche.Json.parseAfterMember_comma (by rw [h1]; exact hcm), h2, hm]

set_option linter.unusedVariables false in
/-- After a payload member: whitespace, `}` at `c2`: the payload's value, up to `c2 + 1`. -/
theorem oconta_close_pj {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c c2 : Nat}
    (hk : OContA L c1 okvs c) (h1 : skipWs (line (L.drop c)) = line (L.drop c2))
    (hb : L[c2]? = some 0x7D#8) (hnl : 0x0A#8 ∉ L.take (c2 + 1)) :
    parseValue (line (L.drop c1)) = some (.obj okvs, line (L.drop (c2 + 1))) := by
  have hcm := line_cons_pj hb (by decide)
  rw [show UInt8.ofBitVec 0x7D#8 = 0x7D from rfl] at hcm
  have := hk [] _ (ConLeche.Json.parseAfterMember_close (by rw [h1]; exact hcm))
  rw [List.append_nil] at this
  exact this

/-! ## C. The decoder -/

/-- The line's members, one more. -/
theorem dlm_append_pj (kvs : List (String × Json)) (k : String) (v : Json) (idx : Option (IdxKey × Nat))
    (pl : LinePayload) :
    decodeLineMembers (kvs ++ [(k, v)]) idx pl =
      (decodeLineMembers kvs idx pl).bind fun (i, p) => decodeLineMember k v i p := by
  induction kvs generalizing idx pl with
  | nil =>
    simp only [List.nil_append, decodeLineMembers]
    show _ = decodeLineMember k v idx pl
    cases decodeLineMember k v idx pl <;> rfl
  | cons kv kvs ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.cons_append, decodeLineMembers]
    cases decodeLineMember k' v' idx pl with
    | error e => rfl
    | ok r =>
      obtain ⟨i, p⟩ := r
      exact ih i p

/-- `decodeMembers` over two runs of members. -/
theorem dm_append_pj {σ : Type} (fields : Key → Option (Field σ)) (a b : List (String × Json)) (seen : UInt32)
    (st : σ) :
    decodeMembers fields (a ++ b) seen st =
      (decodeMembers fields a seen st).bind fun (s, t) => decodeMembers fields b s t := by
  induction a generalizing seen st with
  | nil => rfl
  | cons kv a ih =>
    obtain ⟨k, v⟩ := kv
    simp only [List.cons_append, decodeMembers]
    cases fields (Key.ofString k) with
    | none => rfl
    | some f =>
      simp only
      split
      · rfl
      · cases f.read v st with
        | none => rfl
        | some st' => exact ih _ _

/-- An object's members, one more (a field of the table, not seen, read). -/
theorem dm_step_pj {σ : Type} {fields : Key → Option (Field σ)} {okvs : List (String × Json)} {seen : UInt32}
    {st st' : σ} {f : Field σ} {k : String} {v : Json} {init : σ}
    (h : decodeMembers fields okvs 0 init = .ok (seen, st)) (hf : fields (Key.ofString k) = some f)
    (hs : seen &&& f.mask = 0) (hr : f.read v st = some st') :
    decodeMembers fields (okvs ++ [(k, v)]) 0 init = .ok (seen ||| f.mask, st') := by
  rw [dm_append_pj, h]
  simp only [Except.bind, decodeMembers, hf, hs, hr]
  rfl

/-- An object of one kind at its close: every required bit seen. -/
theorem dobj_close_pj {σ α : Type} {fields : Key → Option (Field σ)} {req : UInt32} {init : σ} {fin : σ → α}
    {okvs : List (String × Json)} {seen : UInt32} {st : σ}
    (h : decodeMembers fields okvs 0 init = .ok (seen, st)) (hq : seen &&& req = req) :
    decodeObject fields req init fin (.obj okvs) = .ok (fin st) := by
  simp only [decodeObject, h, bind, Except.bind, hq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- The kind code of a payload (`PlAt`'s word 0): 0 absent, 23 header, 1/2 names, 3-6 levels, 7-16
and 24 expressions, 17-22 declarations. -/
def plCode : LinePayload → Nat
  | .absent => 0
  | .header => 23
  | .name (.str _ _) => 1
  | .name (.num _ _) => 2
  | .level (.succ _) => 3
  | .level (.max _ _) => 4
  | .level (.imax _ _) => 5
  | .level (.param _) => 6
  | .expr (.bvar _) => 7
  | .expr (.sort _) => 8
  | .expr (.const _ _) => 9
  | .expr (.app _ _) => 10
  | .expr (.lam _ _ _ _) => 11
  | .expr (.forallE _ _ _ _) => 12
  | .expr (.letE _ _ _ _ _) => 13
  | .expr (.proj _ _ _) => 14
  | .expr (.natVal _) => 15
  | .expr (.strVal _) => 16
  | .expr (.byteArrayVal _) => 24
  | .decl (.ax _ _) => 17
  | .decl (.defn _ _ _ _) => 18
  | .decl (.thm _ _) => 19
  | .decl (.opaq _ _ _) => 20
  | .decl (.quot _ _) => 21
  | .decl (.ind _ _ _) => 22

/-- `pg_line__end`'s class of a kind code: 1 below 3, 2 below 7, 3 below 17 and at 24, else 0. -/
def clsOf (w0 : Nat) : Nat := if w0 < 3 then 1 else if w0 < 7 then 2 else if w0 < 17 then 3
  else if w0 = 24 then 3 else 0

/-- `PlAt`'s word 0 is the payload's kind code. -/
theorem plAt_code_pj {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {pl : LinePayload} (h : PlAt base L wi lr pl) : wn lr 0 = plCode pl := by
  cases pl with
  | absent => exact h.1
  | header => exact h
  | name r => cases r <;> exact h.1
  | level r => cases r <;> exact h.1
  | expr r => cases r <;> exact h.1
  | decl d => cases d <;> exact h.1

/-- **The record a matched line is** (the index's value from `idxVal`; the absent payload, which `close_pj`'s
hypotheses exclude, gives the header). -/
def recOf : LinePayload → Option (IdxKey × Nat) → LineRec
  | .name r, idx => .name (idxVal idx) r
  | .level r, idx => .level (idxVal idx) r
  | .expr r, idx => .expr (idxVal idx) r
  | .decl d, _ => .decl d
  | .header, _ => .header
  | .absent, _ => .header

/-- The payload and the index key, matched by their codes. -/
theorem close_pj {pl : LinePayload} {idx : Option (IdxKey × Nat)} (hne : plCode pl ≠ 0)
    (hc : idxCode idx = clsOf (plCode pl)) : closeLine pl idx = .ok (recOf pl idx) := by
  rcases idx with _ | ⟨_ | _ | _, i⟩ <;>
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode, clsOf, idxCode, closeLine, recOf, idxVal]

/-- **The line's record**: its text is the object of `kvs`, whose members decode to a payload and an index key
that match. -/
theorem lineRecord_pj {L : List (BitVec 8)} {kvs : List (String × Json)} {idx : Option (IdxKey × Nat)}
    {pl : LinePayload} (ht : parseText (line L) = some (.obj kvs))
    (hd : decodeLineMembers kvs none .absent = .ok (idx, pl)) (hne : plCode pl ≠ 0)
    (hc : idxCode idx = clsOf (plCode pl)) : lineRecord (line L) = some (recOf pl idx) := by
  rw [lineRecord_link, ht]
  simp only [Option.bind_some, decodeLine, hd, bind, Except.bind]
  rw [close_pj hne hc]
  rfl

/-- `ByteArray.toList`'s loop. -/
theorem bytes_loop_eq_pj (a : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
  fun_induction ByteArray.toList.loop a i r with
  | case1 i r h ih =>
    rw [ih]
    have h' : i < a.data.toList.length := by simp only [Array.length_toList]; exact h
    rw [List.drop_eq_getElem_cons h', List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos a.data i h
  | case2 i r h =>
    have h' : a.data.toList.length ≤ i := by simp only [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h', List.append_nil]

theorem bytes_toList_data_pj (a : ByteArray) : a.toList = a.data.toList := by
  rw [ByteArray.toList, bytes_loop_eq_pj]; rfl

/-- A string's bytes are its characters' UTF-8 encodings (as in con-leche's `fromUTF8_eq_some_iff`). -/
theorem toUTF8_toList_pj (s : String) : s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  rw [String.toUTF8_eq_toByteArray, bytes_toList_data_pj, ← String.utf8Encode_toList, List.utf8Encode]

/-- A decimal digit's UTF-8 is its one byte. -/
theorem enc_digit_pj {c : Char} (h : c.isDigit = true) :
    String.utf8EncodeChar c = [c.val.toUInt8] ∧ c.val.toUInt8.toNat = c.toNat ∧ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : 48 ≤ c.toNat := by
    have := UInt32.le_iff_toNat_le.mp h1
    simpa using this
  have h2' : c.toNat ≤ 57 := by
    have := UInt32.le_iff_toNat_le.mp h2
    simpa using this
  rcases ConLeche.Json.utf8EncodeChar_bytes c with ⟨_, he⟩ | ⟨hc, _⟩
  · refine ⟨he, ?_, h1', h2'⟩
    rw [UInt32.toNat_toUInt8]
    show c.toNat % 2 ^ 8 = c.toNat
    omega
  · omega

theorem flat_digits_pj : ∀ cs : List Char, (∀ c ∈ cs, c.isDigit = true) →
    cs.flatMap String.utf8EncodeChar = cs.map fun c => c.val.toUInt8
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.flatMap_cons, List.map_cons, (enc_digit_pj (h c List.mem_cons_self)).1,
      flat_digits_pj cs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem foldl_digits_pj : ∀ (cs : List Char), (∀ c ∈ cs, c.isDigit = true) → ∀ a : Nat,
    (cs.map fun c => c.val.toUInt8).foldl (fun n d => 10 * n + (d.toNat - 0x30)) a =
      cs.foldl (fun n c => 10 * n + (c.toNat - 48)) a
  | [], _, _ => rfl
  | c :: cs, h, a => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, (enc_digit_pj (h c List.mem_cons_self)).2.1]
    exact foldl_digits_pj cs (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

/-- A `natVal` literal's bytes are a non-empty run of digits whose value is the literal's (`PaNatVal.DigitsOK`,
`PaNatVal.dv`). -/
theorem natval_digits_pj {s : String} {n : Nat} (h : decimalValue? s = some n) :
    (s.toUTF8.toList ≠ [] ∧ ∀ d ∈ s.toUTF8.toList, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      ConLeche.Json.digitsValue s.toUTF8.toList = n := by
  unfold decimalValue? at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hemp, hall⟩ := hc
    rw [String.all_bool_eq, List.all_eq_true] at hall
    have hne : s.toList ≠ [] := by
      intro he
      rw [String.toList_eq_nil_iff] at he
      subst he
      simp at hemp
    rw [toUTF8_toList_pj, flat_digits_pj _ hall]
    refine ⟨⟨by simpa using hne, ?_⟩, ?_⟩
    · intro d hd
      rw [List.mem_map] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      have := enc_digit_pj (hall c hc)
      rw [this.2.1]
      exact this.2.2
    · rw [ConLeche.Json.digitsValue, foldl_digits_pj _ hall, ← h, String.foldl_eq_foldl_toList]
  · cases h

/-- A string of digit bytes, not empty, is a `natVal` literal (for `pg_line__qdig`). -/
theorem digits_natval_pj {s : String} (hne : s.utf8ByteSize ≠ 0)
    (hd : ∀ b ∈ s.toUTF8.toList, 0x30 ≤ b ∧ b ≤ 0x39) : ∃ n, decimalValue? s = some n := by
  have hs : s ≠ "" := fun he => hne (String.utf8ByteSize_eq_zero_iff.mpr he)
  have hall : ∀ c ∈ s.toList, c.isDigit = true := by
    intro c hc
    have hsub : ∀ b ∈ String.utf8EncodeChar c, 0x30 ≤ b ∧ b ≤ 0x39 := by
      intro b hb
      apply hd
      rw [toUTF8_toList_pj, List.mem_flatMap]
      exact ⟨c, hc, hb⟩
    rcases ConLeche.Json.utf8EncodeChar_bytes c with ⟨hlt, he⟩ | ⟨_, hge⟩
    · rw [he] at hsub
      have hb := hsub _ List.mem_cons_self
      rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt32.toNat_toUInt8] at hb
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le]
      have hv : c.val.toNat = c.toNat := rfl
      simp only [hv] at hb ⊢
      constructor
      · show 48 ≤ c.toNat
        have : c.toNat % 2 ^ 8 = c.toNat := by omega
        simp at hb; omega
      · show c.toNat ≤ 57
        have : c.toNat % 2 ^ 8 = c.toNat := by omega
        simp at hb; omega
    · exfalso
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (String.utf8EncodeChar_ne_nil (c := c))
      have h1 := hge b hb
      have h2 := (hsub b hb).2
      rw [UInt8.le_iff_toNat_le] at h1 h2
      simp at h1 h2
      omega
  unfold decimalValue?
  have hemp : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hs
  have hall' : s.all Char.isDigit = true := by
    rw [String.all_bool_eq, List.all_eq_true]; exact hall
  simp only [hemp, hall', Bool.not_false, Bool.and_self, ↓reduceIte]
  exact ⟨_, rfl⟩

end ConLecheX86.Prove.F1.PgLine
