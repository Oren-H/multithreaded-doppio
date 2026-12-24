-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F1.PgMeta
import ConLecheX86.Prove.F1.PsStrSpec
import ConLeche.Verify.Scan.Proof.JsonParseCorrect
import ConLeche.Verify.Scan.Proof.Scalars

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta

open ConLeche (Json)

/-! ## The value side: ghost frames -/

inductive Frame_mt where
  | arr (vs : List Json)
  | obj (kvs : List (String × Json)) (k : String)

/-- The byte that closes a frame's container. -/
def Frame_mt.close : Frame_mt → BitVec 8
  | .arr _ => 93#8
  | .obj _ _ => 125#8

/-- The explicit stack's bytes for the frames `fs` (innermost first): their closing bytes, outermost first. -/
def stk_mt (fs : List Frame_mt) : List (BitVec 8) := (fs.map Frame_mt.close).reverse

/-- If the innermost open value ends as `(v, r)`, the whole header value is read: by recursion on the frames. -/
def After_mt (L : List (BitVec 8)) : List Frame_mt → Json → List UInt8 → Prop
  | [], v, r => ∃ kvs, v = .obj kvs ∧ Json.parseValue (line L) = some (v, r)
  | .arr vs :: fs, v, r => ∀ ws r', Json.parseAfterElement r = some (ws, r') → After_mt L fs (.arr (vs ++ v :: ws)) r'
  | .obj kvs k :: fs, v, r => ∀ ws r', Json.parseAfterMember r = some (ws, r') →
      After_mt L fs (.obj (kvs ++ (k, v) :: ws)) r'

/-- VALUE at `i` with the frames `fs`. -/
def VInv_mt (L : List (BitVec 8)) (fs : List Frame_mt) (i : Nat) : Prop :=
  ∀ v r, Json.parseValue (line (L.drop i)) = some (v, r) → After_mt L fs v r

/-- MEMBER at `i` (a key's quote) inside an object with the members `kvs` read, the outer frames `fs`. -/
def MInv_mt (L : List (BitVec 8)) (fs : List Frame_mt) (kvs : List (String × Json)) (i : Nat) : Prop :=
  ∀ ws r, Json.parseMembers (line (L.drop i)) = some (ws, r) → After_mt L fs (.obj (kvs ++ ws)) r

/-! ## The cut table -/

inductive Cut_mt where
  | entry
  | value (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8))
  | digits (s0 c0 c : Nat) (fs : List Frame_mt) (bs : List (BitVec 8))
  | str (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8))
  | arr (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8))
  | obj (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8))
  | member (i : Nat) (kvs : List (String × Json)) (fs : List Frame_mt) (bs : List (BitVec 8))
  | after (e : Nat) (fs : List Frame_mt) (v : Json) (bs : List (BitVec 8))
  | comma (e j : Nat) (f : Frame_mt) (fs : List Frame_mt) (v : Json) (bs : List (BitVec 8))

variable [XHost]

/-- What holds at every cut but the entry: the frame (`rsp` 40 below the entry's, aligned for a call; r13, r14,
r15, DF, the machine constants kept), `r12` = the stack's base `B`, `rbp` = the depth `d`, `rbx` = the cursor
`p + i` with no LF before it, the stack's bytes `bs` (`cap` of them), the access facts. -/
def Common_mt (x : MArgs) (t : MachineData) (bs : List (BitVec 8)) (d i : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r12.toBitVec = x.B ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 d ∧
  s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 i ∧ 0x0A#8 ∉ x.L.take i ∧
  LineInv x.L ∧ x.B.toNat ≤ x.lim.toNat ∧ bs.length = x.cap ∧ d ≤ x.cap ∧
  RdOK x.p x.L.length ∧ RdOK x.B x.cap ∧ WrOK x.B x.cap ∧ StackAt 48 t.regs.rsp.toBitVec

/-- The memory at every cut but the entry, relative to the cut's `rsp` `r`: the return cell, the three saved
words, the 16 bytes of locals (the word at `r` holds the capacity `lim - B`), the call's return slot and the
callees' empty grant, the lend of the line, the stack's words and bytes `bs`, the caller's frame `R`. -/
def CutMem_mt (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) (bs : List (BitVec 8)) (r : BitVec 64) :
    SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  memRegion (r + 8#64) 8 ∗ (r ↦₆₄ (x.lim - x.B)) ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 0) 0 ∗
  (((x.p ↦ᵣ x.L) ∗ ((x.S + 680#64) ↦₆₄ x.B) ∗ ((x.S + 688#64) ↦₆₄ x.lim) ∗ (x.B ↦ₛ bs)) ∗ R)

def cuts_mt (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut_mt where
  lab
    | .entry => "pg_meta"
    | .value .. => "pg_meta__value"
    | .digits .. => "pg_meta__digits"
    | .str .. => "pg_meta__str"
    | .arr .. => "pg_meta__arr"
    | .obj .. => "pg_meta__obj"
    | .member .. => "pg_meta__member"
    | .after .. => "pg_meta__after"
    | .comma .. => "pg_meta__comma"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ metaC.args x s ∧ metaC.acc x s ∧ StackAt 48 s.regs.rsp.toBitVec
    | .value i fs bs => fun s => Common_mt x t bs fs.length i s ∧ bs.take fs.length = stk_mt fs ∧ VInv_mt x.L fs i
    | .digits s0 c0 c fs bs => fun s => Common_mt x t bs fs.length c s ∧ bs.take fs.length = stk_mt fs ∧
        VInv_mt x.L fs s0 ∧ (c0 = s0 ∨ (c0 = s0 + 1 ∧ x.L[s0]? = some 0x2D#8)) ∧ c0 ≤ c ∧
        (∀ j (hj : j < x.L.length), c0 ≤ j → j ≤ c → ConLeche.Json.isDigit (UInt8.ofBitVec x.L[j]) = true) ∧
        x.L[c0]? ≠ some 0x30#8
    | .str i fs bs => fun s => Common_mt x t bs fs.length i s ∧ bs.take fs.length = stk_mt fs ∧ VInv_mt x.L fs i ∧
        x.L[i]? = some 0x22#8
    | .arr i fs bs => fun s => Common_mt x t bs fs.length i s ∧ bs.take fs.length = stk_mt fs ∧ VInv_mt x.L fs i ∧
        x.L[i]? = some 0x5B#8
    | .obj i fs bs => fun s => Common_mt x t bs fs.length i s ∧ bs.take fs.length = stk_mt fs ∧ VInv_mt x.L fs i ∧
        x.L[i]? = some 0x7B#8
    | .member i kvs fs bs => fun s => Common_mt x t bs (fs.length + 1) i s ∧
        bs.take (fs.length + 1) = stk_mt fs ++ [125#8] ∧ MInv_mt x.L fs kvs i
    | .after e fs v bs => fun s => Common_mt x t bs fs.length e s ∧ bs.take fs.length = stk_mt fs ∧
        After_mt x.L fs v (line (x.L.drop e))
    | .comma e j f fs v bs => fun s => Common_mt x t bs (fs.length + 1) j s ∧ bs.take (fs.length + 1) = stk_mt (f :: fs) ∧
        After_mt x.L (f :: fs) v (line (x.L.drop e)) ∧
        ConLeche.Json.skipWs (line (x.L.drop e)) = line (x.L.drop j) ∧ x.L[j]? = some 0x2C#8
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (metaC.pre x t.noMem ∗ R))
    | .value _ _ bs | .digits _ _ _ _ bs | .str _ _ bs | .arr _ _ bs | .obj _ _ bs | .member _ _ _ bs
    | .after _ _ _ bs | .comma _ _ _ _ _ bs => fun s => Satisfies (CutMem_mt x R ra t bs s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 4 * x.L.length + 8
    | .value i .. => fun _ => 4 * (x.L.length - i) + 3
    | .digits _ _ c .. => fun _ => 4 * (x.L.length - c) + 1
    | .str i .. | .arr i .. | .obj i .. => fun _ => 4 * (x.L.length - i) + 2
    | .member i .. => fun _ => 4 * (x.L.length - i) + 3
    | .after e .. => fun _ => 4 * (x.L.length - e) + 3
    | .comma _ j .. => fun _ => 4 * (x.L.length - j) + 2

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)

/-! ## Bytes and the line -/

theorem ofBitVec_eq_mt {a : BitVec 8} {c : UInt8} (h : UInt8.ofBitVec a = c) : a = c.toBitVec := by
  rw [← h]

theorem nolf_of_bytesU_mt {l : List (BitVec 8)} (h : (10 : UInt8) ∉ bytesU l) : 0x0A#8 ∉ l := by
  intro hm
  apply h
  simp only [bytesU, List.mem_map]
  exact ⟨_, hm, rfl⟩

theorem nolf_add_mt {L : List (BitVec 8)} {i n : Nat} (h1 : 0x0A#8 ∉ L.take i)
    (h2 : 0x0A#8 ∉ (L.drop i).take n) : 0x0A#8 ∉ L.take (i + n) := by
  rw [List.take_add]; simp only [List.mem_append, not_or]; exact ⟨h1, h2⟩

theorem nolf_one_mt {L : List (BitVec 8)} {i : Nat} (hi : i < L.length) (h : L[i] ≠ 0x0A#8) :
    0x0A#8 ∉ (L.drop i).take 1 := by
  rw [take1_of_lt hi, List.mem_singleton]; exact fun h' => h h'.symm

theorem nolf_succ_mt {L : List (BitVec 8)} {i : Nat} (hno : 0x0A#8 ∉ L.take i) (hi : i < L.length)
    (h : L[i] ≠ 0x0A#8) : 0x0A#8 ∉ L.take (i + 1) :=
  nolf_add_mt hno (nolf_one_mt hi h)

/-- No LF before the cursor: the cursor is at or before the line invariant's LF. -/
theorem cur_le_mt {L : List (BitVec 8)} {e i : Nat} (he : L[e]? = some 0x0A#8) (hno : 0x0A#8 ∉ L.take i) :
    i ≤ e := by
  rcases Nat.lt_or_ge e i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h' => absurd h h'), he]⟩
  · exact h

theorem ne_of_nolf_mt {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (j : Nat) (hj : j < n)
    (hjl : j < L.length) : L[j] ≠ 0x0A#8 := by
  intro he
  apply h
  have e : (L.take n)[j]'(by simp; lia) = L[j] := List.getElem_take
  rw [← he, ← e]
  exact List.getElem_mem _

/-- The line from `i` on, after `n` bytes without a LF, is the line from `i + n` on. -/
theorem lineAt_drop_mt {L : List (BitVec 8)} {i n : Nat} (hn : i + n ≤ L.length)
    (h : 0x0A#8 ∉ (L.drop i).take n) : (line (L.drop i)).drop n = line (L.drop (i + n)) := by
  have hk : n ≤ (L.drop i).length := by rw [List.length_drop]; lia
  rw [line_drop hk (fun j hj => ne_of_nolf_mt h j hj (by lia))]
  have hlen : (bytesU ((L.drop i).take n)).length = n := by
    rw [bytesU_length, List.length_take]; lia
  rw [List.drop_left' hlen, List.drop_drop]

/-- The line from `i` on starts with the window of `n` bytes at `i` (no LF in it). -/
theorem line_win_mt {L : List (BitVec 8)} {i n : Nat} {cs : List UInt8} (hn : i + n ≤ L.length)
    (hw : bytesU ((L.drop i).take n) = cs) (h10 : (10 : UInt8) ∉ cs) :
    line (L.drop i) = cs ++ line (L.drop (i + n)) := by
  have hno : 0x0A#8 ∉ (L.drop i).take n := nolf_of_bytesU_mt (by rw [hw]; exact h10)
  have hk : n ≤ (L.drop i).length := by rw [List.length_drop]; lia
  rw [line_drop hk (fun j hj => ne_of_nolf_mt hno j hj (by lia)), hw, List.drop_drop]

/-- The window at `i` of `n + 1` bytes: the byte at `i`, then the window at `i + 1`. -/
theorem win_cons_mt {L : List (BitVec 8)} {i n : Nat} {cs : List UInt8} (hi : i < L.length)
    (hw : bytesU ((L.drop (i + 1)).take n) = cs) :
    bytesU ((L.drop i).take (n + 1)) = UInt8.ofBitVec L[i] :: cs := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]
  simp only [bytesU, List.map_cons] at hw ⊢
  rw [hw]

/-- The line from `j` on does not start with the byte `b` when `L[j] ≠ b` (and `b` is not a LF). -/
theorem line_head_ne_mt {L : List (BitVec 8)} {j : Nat} {b : BitVec 8} (hjl : j < L.length) (hc : L[j] ≠ b)
    (hb : b ≠ 0x0A#8) : ∀ r, line (L.drop j) ≠ UInt8.ofBitVec b :: r := by
  intro r h
  by_cases h10 : L[j] = 0x0A#8
  · rw [line_of_lf hjl h10] at h; cases h
  · rw [line_of_ne hjl h10] at h
    have := (List.cons.inj h).1
    exact hc (by have e := congrArg UInt8.toBitVec this; simpa using e)

theorem skipWs_len_mt (l : List UInt8) : (Json.skipWs l).length ≤ l.length :=
  (List.dropWhile_suffix (l := l) (p := Json.isWs)).length_le

/-! ## The parser, one step -/

theorem parseValue_obj_mt (t : List UInt8) :
    Json.parseValue (0x7B :: t) = (Json.parseObjectRest t).map fun (kvs, r) => (.obj kvs, r) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_arr_mt (t : List UInt8) :
    Json.parseValue (0x5B :: t) = (Json.parseArrayRest t).map fun (xs, r) => (.arr xs, r) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_str_mt (t : List UInt8) :
    Json.parseValue (0x22 :: t) = (Json.parseStringRest t).map fun (s, r) => (.str s, r) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_null_mt (t : List UInt8) : Json.parseValue ([0x6E, 0x75, 0x6C, 0x6C] ++ t) = some (.null, t) := by
  rw [Json.parseValue.eq_def]; simp [Json.literal]

theorem parseValue_true_mt (t : List UInt8) :
    Json.parseValue ([0x74, 0x72, 0x75, 0x65] ++ t) = some (.bool true, t) := by
  rw [Json.parseValue.eq_def]; simp [Json.literal]

theorem parseValue_false_mt (t : List UInt8) :
    Json.parseValue ([0x66, 0x61, 0x6C, 0x73, 0x65] ++ t) = some (.bool false, t) := by
  rw [Json.parseValue.eq_def]; simp [Json.literal]

theorem parseValue_num_mt {c : UInt8} (hc : Json.isDigit c = true ∨ c = 0x2D) (t : List UInt8) :
    Json.parseValue (c :: t) = (Json.parseNumber (c :: t)).map fun (n, r) => (.num n, r) := by
  have h1 : c ≠ 0x22 := by rintro rfl; rcases hc with h | h <;> revert h <;> decide
  have h2 : c ≠ 0x5B := by rintro rfl; rcases hc with h | h <;> revert h <;> decide
  have h3 : c ≠ 0x7B := by rintro rfl; rcases hc with h | h <;> revert h <;> decide
  have h4 : c ≠ 0x6E := by rintro rfl; rcases hc with h | h <;> revert h <;> decide
  have h5 : c ≠ 0x74 := by rintro rfl; rcases hc with h | h <;> revert h <;> decide
  have h6 : c ≠ 0x66 := by rintro rfl; rcases hc with h | h <;> revert h <;> decide
  rw [Json.parseValue.eq_def]; simp [h1, h2, h3, h4, h5, h6]

/-! ## The first state and the leaves -/

/-- The first state: the byte at the cursor is `{`, no frame open. -/
theorem vinv_entry_mt {L : List (BitVec 8)} (h0 : 0 < L.length) (hb : L[0] = 0x7B#8) : VInv_mt L [] 0 := by
  intro v r hv
  rw [List.drop_zero] at hv
  have hv' := hv
  rw [show line L = line (L.drop 0) by rw [List.drop_zero], line_of_ne h0 (by rw [hb]; decide), hb] at hv'
  rw [show UInt8.ofBitVec 0x7B#8 = 0x7B from rfl, parseValue_obj_mt] at hv'
  cases ho : Json.parseObjectRest (line (L.drop (0 + 1))) with
  | none => rw [ho] at hv'; cases hv'
  | some p =>
    obtain ⟨kvs, r'⟩ := p
    rw [ho] at hv'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv'
    exact ⟨kvs, hv'.1.symm, hv⟩

/-- A string at `i` (read by `pg_skip_str` from `i + 1`): AFTER at its end. -/
theorem vinv_str_mt {L : List (BitVec 8)} {fs : List Frame_mt} {i n : Nat} {str : String}
    (hv : VInv_mt L fs i) (hi : i < L.length) (hb : L[i] = 0x22#8) (hn : i + 1 + n ≤ L.length)
    (hno : 0x0A#8 ∉ (L.drop (i + 1)).take n)
    (hs : Json.parseStringRest (line (L.drop (i + 1))) = some (str, (line (L.drop (i + 1))).drop n)) :
    After_mt L fs (.str str) (line (L.drop (i + 1 + n))) := by
  apply hv
  rw [line_of_ne hi (by rw [hb]; decide), hb, show UInt8.ofBitVec 0x22#8 = 0x22 from rfl, parseValue_str_mt, hs,
    lineAt_drop_mt hn hno]
  rfl

/-- A literal of `n` bytes at `i`: AFTER after it. -/
theorem vinv_lit_mt {L : List (BitVec 8)} {fs : List Frame_mt} {i n : Nat} {cs : List UInt8} {v : Json}
    (hv : VInv_mt L fs i) (hn : i + n ≤ L.length) (hw : bytesU ((L.drop i).take n) = cs) (h10 : (10 : UInt8) ∉ cs)
    (hp : ∀ t, Json.parseValue (cs ++ t) = some (v, t)) : After_mt L fs v (line (L.drop (i + n))) := by
  apply hv
  rw [line_win_mt hn hw h10, hp]

/-! ## Numbers -/

theorem takeWhile_digits_mt {D rest : List UInt8} (hD : ∀ a ∈ D, Json.isDigit a = true)
    (hr : ∀ c r, rest = c :: r → Json.isDigit c = false) :
    (D ++ rest).takeWhile Json.isDigit = D ∧ (D ++ rest).dropWhile Json.isDigit = rest := by
  induction D with
  | nil =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons c r => simp [hr c r rfl]
  | cons a D ih =>
    have ha := hD a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun b hb => hD b (by simp [hb]))
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, ha, ↓reduceIte]
    exact ⟨by rw [h1], h2⟩

/-- The number's digits `[c0, c]` (the first not `0` unless alone, the next byte not a digit), after an optional
minus at `s0`: AFTER after the last digit. -/
theorem vinv_num_mt {L : List (BitVec 8)} {fs : List Frame_mt} {s0 c0 c : Nat} (hv : VInv_mt L fs s0)
    (hneg : c0 = s0 ∨ (c0 = s0 + 1 ∧ L[s0]? = some 0x2D#8)) (hc : c0 ≤ c) (hcl : c + 1 < L.length)
    (hd : ∀ j (hj : j < L.length), c0 ≤ j → j ≤ c → Json.isDigit (UInt8.ofBitVec L[j]) = true)
    (hz : L[c0]? = some 0x30#8 → c = c0) (hnd : Json.isDigit (UInt8.ofBitVec L[c + 1]) = false) :
    ∃ n, After_mt L fs (.num n) (line (L.drop (c + 1))) := by
  have hc0l : c0 < L.length := by lia
  obtain ⟨D, hDdef⟩ : ∃ D, D = bytesU ((L.drop c0).take (c + 1 - c0)) := ⟨_, rfl⟩
  have hDl : D.length = c + 1 - c0 := by rw [hDdef, bytesU_length, List.length_take, List.length_drop]; lia
  have hDd : ∀ a ∈ D, Json.isDigit a = true := by
    intro a ha
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem ha
    rw [hDl] at hj
    rw [← he]
    simp only [hDdef, bytesU, List.getElem_map, List.getElem_take, List.getElem_drop]
    exact hd (c0 + j) (by lia) (by lia) (by lia)
  have h10 : (10 : UInt8) ∉ D := fun h => by have := hDd 10 h; revert this; decide
  have hline : line (L.drop c0) = D ++ line (L.drop (c + 1)) := by
    have := line_win_mt (L := L) (i := c0) (n := c + 1 - c0) (by lia) hDdef.symm h10
    rwa [show c0 + (c + 1 - c0) = c + 1 by lia] at this
  have hrest : ∀ b r, line (L.drop (c + 1)) = b :: r → Json.isDigit b = false := by
    intro b r h
    by_cases h10' : L[c + 1] = 0x0A#8
    · rw [line_of_lf hcl h10'] at h; cases h
    · rw [line_of_ne hcl h10'] at h
      rw [← (List.cons.inj h).1]; exact hnd
  obtain ⟨htw, hdw⟩ := takeWhile_digits_mt hDd hrest
  have hD0 : D = UInt8.ofBitVec L[c0] :: D.tail := by
    have : D = bytesU (L[c0] :: (L.drop (c0 + 1)).take (c - c0)) := by
      rw [hDdef, List.drop_eq_getElem_cons hc0l, show c + 1 - c0 = (c - c0) + 1 by lia, List.take_succ_cons]
    rw [this]; rfl
  have hint : Json.parseInt (D ++ line (L.drop (c + 1))) =
      some (ConLeche.Json.digitsValue D, line (L.drop (c + 1))) := by
    unfold Json.parseInt
    simp only [htw, hdw]
    have hne : D.isEmpty = false := by rw [hD0]; rfl
    have hz' : (D.head? == some 0x30 && D.length != 1) = false := by
      rw [hD0]
      simp only [List.head?_cons]
      by_cases h30 : UInt8.ofBitVec L[c0] = 0x30
      · have := hz (by rw [List.getElem?_eq_getElem hc0l, ofBitVec_eq_mt h30]; rfl)
        have hl : D.length = 1 := by rw [hDl]; lia
        rw [← hD0, hl]; simp
      · simp [h30]
    rw [hne, hz']
    rfl
  have hd0 : Json.isDigit (UInt8.ofBitVec L[c0]) = true := hd c0 hc0l (Nat.le_refl _) hc
  rcases hneg with he | ⟨he, hm⟩
  · subst he
    refine ⟨(ConLeche.Json.digitsValue D : Int), hv _ _ ?_⟩
    have hcons : D ++ line (L.drop (c + 1)) = UInt8.ofBitVec L[c0] :: (D.tail ++ line (L.drop (c + 1))) := by
      conv => lhs; rw [hD0]
      rfl
    rw [hline, hcons, parseValue_num_mt (Or.inl hd0), ← hcons]
    have hnm : ∀ t, D ++ line (L.drop (c + 1)) ≠ 0x2D :: t := by
      intro t h
      rw [hD0, List.cons_append] at h
      have := (List.cons.inj h).1
      rw [this] at hd0; revert hd0; decide
    unfold Json.parseNumber
    split
    · rename_i t h; exact absurd h (hnm t)
    · rw [hint]; rfl
  · subst he
    have hs0 : s0 < L.length := by lia
    have hm' : L[s0] = 0x2D#8 := by rw [List.getElem?_eq_getElem hs0] at hm; exact Option.some.inj hm
    refine ⟨-(ConLeche.Json.digitsValue D : Int), hv _ _ ?_⟩
    rw [line_of_ne hs0 (by rw [hm']; decide), hm', show UInt8.ofBitVec 0x2D#8 = 0x2D from rfl,
      parseValue_num_mt (Or.inr rfl), hline]
    unfold Json.parseNumber
    simp only [hint]
    rfl

/-! ## Arrays and objects -/

theorem vinv_arr_close_mt {L : List (BitVec 8)} {fs : List Frame_mt} {i j : Nat} (hv : VInv_mt L fs i)
    (hi : i < L.length) (hb : L[i] = 0x5B#8) (hj : Json.skipWs (line (L.drop (i + 1))) = line (L.drop j))
    (hjl : j < L.length) (hc : L[j] = 0x5D#8) : After_mt L fs (.arr []) (line (L.drop (j + 1))) := by
  apply hv
  rw [line_of_ne hi (by rw [hb]; decide), hb, show UInt8.ofBitVec 0x5B#8 = 0x5B from rfl, parseValue_arr_mt,
    Json.parseArrayRest_close (r := line (L.drop (j + 1)))
      (by rw [hj, line_of_ne hjl (by rw [hc]; decide), hc]; rfl)]
  rfl

theorem parseElements_some_mt {l r r' : List UInt8} {v : Json} {ws : List Json}
    (h1 : Json.parseValue l = some (v, r)) (h2 : Json.parseAfterElement r = some (ws, r')) :
    Json.parseElements l = some (v :: ws, r') := by
  rw [Json.parseElements_eq, h1]
  simp [ConLeche.Frontend.parseValue_length h1, h2]

theorem vinv_arr_open_mt {L : List (BitVec 8)} {fs : List Frame_mt} {i j : Nat} (hv : VInv_mt L fs i)
    (hi : i < L.length) (hb : L[i] = 0x5B#8) (hj : Json.skipWs (line (L.drop (i + 1))) = line (L.drop j))
    (hjl : j < L.length) (hc : L[j] ≠ 0x5D#8) : VInv_mt L (.arr [] :: fs) j := by
  intro v r hpv ws r' hae
  have hne : ∀ r, Json.skipWs (line (L.drop (i + 1))) ≠ 0x5D :: r := by
    rw [hj]; exact line_head_ne_mt hjl hc (by decide)
  have := hv (.arr (v :: ws)) r' (by
    rw [line_of_ne hi (by rw [hb]; decide), hb, show UInt8.ofBitVec 0x5B#8 = 0x5B from rfl, parseValue_arr_mt,
      Json.parseArrayRest_open hne, hj, parseElements_some_mt hpv hae]
    rfl)
  simpa using this

theorem vinv_obj_close_mt {L : List (BitVec 8)} {fs : List Frame_mt} {i j : Nat} (hv : VInv_mt L fs i)
    (hi : i < L.length) (hb : L[i] = 0x7B#8) (hj : Json.skipWs (line (L.drop (i + 1))) = line (L.drop j))
    (hjl : j < L.length) (hc : L[j] = 0x7D#8) : After_mt L fs (.obj []) (line (L.drop (j + 1))) := by
  apply hv
  rw [line_of_ne hi (by rw [hb]; decide), hb, show UInt8.ofBitVec 0x7B#8 = 0x7B from rfl, parseValue_obj_mt,
    Json.parseObjectRest_close (r := line (L.drop (j + 1)))
      (by rw [hj, line_of_ne hjl (by rw [hc]; decide), hc]; rfl)]
  rfl

theorem vinv_obj_open_mt {L : List (BitVec 8)} {fs : List Frame_mt} {i j : Nat} (hv : VInv_mt L fs i)
    (hi : i < L.length) (hb : L[i] = 0x7B#8) (hj : Json.skipWs (line (L.drop (i + 1))) = line (L.drop j))
    (hjl : j < L.length) (hc : L[j] ≠ 0x7D#8) : MInv_mt L fs [] j := by
  intro ws r hpm
  have hne : ∀ r, Json.skipWs (line (L.drop (i + 1))) ≠ 0x7D :: r := by
    rw [hj]; exact line_head_ne_mt hjl hc (by decide)
  have := hv (.obj ws) r (by
    rw [line_of_ne hi (by rw [hb]; decide), hb, show UInt8.ofBitVec 0x7B#8 = 0x7B from rfl, parseValue_obj_mt,
      Json.parseObjectRest_open hne, hj, hpm]
    rfl)
  simpa using this

/-- MEMBER: the key (read by `pg_skip_str`), whitespace, `:`, whitespace: VALUE inside the object. -/
theorem minv_member_mt {L : List (BitVec 8)} {fs : List Frame_mt} {kvs : List (String × Json)} {i n j1 j2 : Nat}
    {str : String} (hm : MInv_mt L fs kvs i) (hi : i < L.length) (hb : L[i] = 0x22#8) (hn : i + 1 + n ≤ L.length)
    (hno : 0x0A#8 ∉ (L.drop (i + 1)).take n)
    (hs : Json.parseStringRest (line (L.drop (i + 1))) = some (str, (line (L.drop (i + 1))).drop n))
    (hj1 : Json.skipWs (line (L.drop (i + 1 + n))) = line (L.drop j1)) (hj1l : j1 < L.length)
    (hc : L[j1] = 0x3A#8) (hj2 : Json.skipWs (line (L.drop (j1 + 1))) = line (L.drop j2)) :
    VInv_mt L (.obj kvs str :: fs) j2 := by
  intro v r hpv ws r' ham
  have hs' : Json.parseStringRest (line (L.drop (i + 1))) = some (str, line (L.drop (i + 1 + n))) := by
    rw [hs, lineAt_drop_mt hn hno]
  have h2 : Json.skipWs (line (L.drop (i + 1 + n))) = 0x3A :: line (L.drop (j1 + 1)) := by
    rw [hj1, line_of_ne hj1l (by rw [hc]; decide), hc]; rfl
  have h3 : Json.parseValue (Json.skipWs (line (L.drop (j1 + 1)))) = some (v, r) := by rw [hj2]; exact hpv
  have h4 : r.length < (line (L.drop (i + 1))).length := by
    have a1 := ConLeche.Frontend.parseValue_length hpv
    have a2 := skipWs_len_mt (line (L.drop (j1 + 1)))
    have a3 := congrArg List.length h2
    have a4 := skipWs_len_mt (line (L.drop (i + 1 + n)))
    have a5 := congrArg List.length (lineAt_drop_mt hn hno)
    rw [hj2] at a2
    simp only [List.length_cons, List.length_drop] at a3 a5
    lia
  have := hm ((str, v) :: ws) r' (by
    rw [line_of_ne hi (by rw [hb]; decide), hb, show UInt8.ofBitVec 0x22#8 = 0x22 from rfl,
      Json.parseMembers_member hs' h2 h3 h4, ham]
    rfl)
  exact this

/-! ## AFTER -/

/-- The innermost container with its value `v` added. -/
def Frame_mt.add : Frame_mt → Json → Json
  | .arr vs, v => .arr (vs ++ [v])
  | .obj kvs k, v => .obj (kvs ++ [(k, v)])

/-- AFTER, the closing byte of the innermost container: AFTER in the outer frames, the container complete. -/
theorem after_close_mt {L : List (BitVec 8)} {f : Frame_mt} {fs : List Frame_mt} {v : Json} {e j : Nat}
    (ha : After_mt L (f :: fs) v (line (L.drop e))) (hj : Json.skipWs (line (L.drop e)) = line (L.drop j))
    (hjl : j < L.length) (hc : L[j] = f.close) : After_mt L fs (f.add v) (line (L.drop (j + 1))) := by
  cases f with
  | arr vs =>
    have hc' : L[j] = 0x5D#8 := hc
    have := ha [] (line (L.drop (j + 1))) (Json.parseAfterElement_close
      (by rw [hj, line_of_ne hjl (by rw [hc']; decide), hc']; rfl))
    exact this
  | obj kvs k =>
    have hc' : L[j] = 0x7D#8 := hc
    have := ha [] (line (L.drop (j + 1))) (Json.parseAfterMember_close
      (by rw [hj, line_of_ne hjl (by rw [hc']; decide), hc']; rfl))
    exact this

/-- AFTER, a comma in an array: VALUE at the next element. -/
theorem comma_arr_mt {L : List (BitVec 8)} {vs : List Json} {fs : List Frame_mt} {v : Json} {e j k : Nat}
    (ha : After_mt L (.arr vs :: fs) v (line (L.drop e))) (hj : Json.skipWs (line (L.drop e)) = line (L.drop j))
    (hjl : j < L.length) (hc : L[j] = 0x2C#8) (hk : Json.skipWs (line (L.drop (j + 1))) = line (L.drop k)) :
    VInv_mt L (.arr (vs ++ [v]) :: fs) k := by
  intro v' r hpv ws r' hae
  have h1 : Json.skipWs (line (L.drop e)) = 0x2C :: line (L.drop (j + 1)) := by
    rw [hj, line_of_ne hjl (by rw [hc]; decide), hc]; rfl
  have := ha (v' :: ws) r' (by
    rw [Json.parseAfterElement_comma h1, hk, parseElements_some_mt hpv hae])
  simpa using this

/-- AFTER, a comma in an object: MEMBER at the next key. -/
theorem comma_obj_mt {L : List (BitVec 8)} {kvs : List (String × Json)} {k' : String} {fs : List Frame_mt} {v : Json}
    {e j k : Nat} (ha : After_mt L (.obj kvs k' :: fs) v (line (L.drop e)))
    (hj : Json.skipWs (line (L.drop e)) = line (L.drop j)) (hjl : j < L.length) (hc : L[j] = 0x2C#8)
    (hk : Json.skipWs (line (L.drop (j + 1))) = line (L.drop k)) :
    MInv_mt L fs (kvs ++ [(k', v)]) k := by
  intro ws r hpm
  have h1 : Json.skipWs (line (L.drop e)) = 0x2C :: line (L.drop (j + 1)) := by
    rw [hj, line_of_ne hjl (by rw [hc]; decide), hc]; rfl
  have := ha ws r (by rw [Json.parseAfterMember_comma h1, hk, hpm])
  simpa using this

/-- AFTER with no frame open: the header's value is read, an object, `e` bytes from the cursor. -/
theorem after_done_mt {L : List (BitVec 8)} {v : Json} {e : Nat} (ha : After_mt L [] v (line (L.drop e)))
    (he : e ≤ L.length) (hno : 0x0A#8 ∉ L.take e) :
    ∃ kvs, Json.parseValue (line L) = some (.obj kvs, (line L).drop e) := by
  obtain ⟨kvs, rfl, hp⟩ := ha
  refine ⟨kvs, ?_⟩
  have := lineAt_drop_mt (L := L) (i := 0) (n := e) (by lia) (by rw [List.drop_zero]; exact hno)
  rw [List.drop_zero, Nat.zero_add] at this
  rw [this]; exact hp

/-! ## The explicit stack -/

theorem stk_cons_mt (f : Frame_mt) (fs : List Frame_mt) : stk_mt (f :: fs) = stk_mt fs ++ [f.close] := by
  simp [stk_mt]

theorem stk_length_mt (fs : List Frame_mt) : (stk_mt fs).length = fs.length := by simp [stk_mt]

theorem replace_len_mt {bs : List (BitVec 8)} {d : Nat} (hd : d < bs.length) (b : BitVec 8) :
    (replaceWindow bs d 1 [b]).length = bs.length := by
  simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, List.length_singleton]
  lia

/-- A push: the byte `b` stored at the depth `d`. -/
theorem push_mt {bs pre : List (BitVec 8)} {d : Nat} (hd : d < bs.length) (ht : bs.take d = pre) (b : BitVec 8) :
    (replaceWindow bs d 1 [b]).take (d + 1) = pre ++ [b] := by
  have hl : (bs.take d).length = d := by rw [List.length_take]; lia
  rw [← ht]
  simp only [replaceWindow, List.append_assoc]
  rw [List.take_append, hl, List.take_take, show min (d + 1) d = d by lia, show d + 1 - d = 1 by lia]
  simp

/-- A pop: the stack below the top. -/
theorem pop_mt {bs pre : List (BitVec 8)} {d : Nat} {b : BitVec 8} (ht : bs.take (d + 1) = pre ++ [b])
    (hl : pre.length = d) : bs.take d = pre := by
  have h1 : bs.take d = (bs.take (d + 1)).take d := by
    rw [List.take_take, show min d (d + 1) = d by lia]
  rw [h1, ht, List.take_append_of_le_length (by lia), List.take_of_length_le (by lia)]

/-- The top byte. -/
theorem top_mt {bs pre : List (BitVec 8)} {d : Nat} {b : BitVec 8} (ht : bs.take (d + 1) = pre ++ [b])
    (hl : pre.length = d) (hd : d < bs.length) : bs[d] = b := by
  have h1 : (bs.take (d + 1))[d]'(by rw [List.length_take]; lia) = bs[d] := List.getElem_take
  have h2 : (pre ++ [b])[d]'(by simp; lia) = b := by
    rw [List.getElem_append_right (by lia)]; simp [hl]
  rw [← h1]
  simp only [ht]
  exact h2

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)

/-! ## Machine-side helpers -/

/-- A loaded word compared with the word of the bytes `cs` (same width): the bytes are `cs`. -/
theorem toBytes_wob_mt (w : Width) (xs : List UInt8) (hx : xs.length = w.bytes) :
    Int.toBytes w.bytes (BitVec.ofInt w.bits (Int.ofBytes xs)).toInt = xs := by
  rw [BitVec.toInt_ofInt]
  have e : (2 : Nat) ^ w.bits = 256 ^ w.bytes := by cases w <;> decide
  rw [e]
  exact Int.toBytes_bmod_ofBytes _ xs hx

theorem wob_eq_mt {w : Width} {bs : List (BitVec 8)} {cs : List UInt8} (hb : bs.length = w.bytes)
    (hc : cs.length = w.bytes) (h : wordOfBytes w bs = wordOfBytes w (cs.map UInt8.toBitVec)) :
    bytesU bs = cs := by
  have h1 := toBytes_wob_mt w (bs.map UInt8.ofBitVec) (by simp [hb])
  have h2 := toBytes_wob_mt w ((cs.map UInt8.toBitVec).map UInt8.ofBitVec) (by simp [hc])
  unfold wordOfBytes at h
  rw [h] at h1
  have h3 := h1.symm.trans h2
  unfold bytesU
  rw [h3]
  simp [List.map_map, Function.comp_def]

/-- The lend of the line, split at an offset. -/
theorem lend_split_mt (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

theorem addr_add_mt (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem addr_one_mt (b : BitVec 64) (x : Nat) : b + BitVec.ofNat 64 x + 1#64 = b + BitVec.ofNat 64 (x + 1) :=
  addr_add_mt b x 1

theorem wpS_ent_mt [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B : SepProp} (hAB : A ⊢ B) (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => h m (Satisfies.mono hAB hm)

/-- A load from read-only bytes inside the memory assertion of a WP goal (the assertion read from the goal). -/
theorem wpS_rd_mt [XHost] {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

/-- At a give-up: the memory handed over is any heap, the caller's frame `R` unchanged. -/
theorem give_mem_mt {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem any_absorb_mt {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_mt h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_mt " ident : tactic
macro_rules
  | `(tactic| xdrop_mt $h) => `(tactic| first | exact $h | (have h' := any_absorb_mt $h; xdrop_mt h'))

theorem kept_trans_mt {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem wob8_mt (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

theorem bytesW8_mt (b : BitVec 8) : bytesW .W8 b = [b] := by
  rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem byte_at_mt {L : List (BitVec 8)} {o : Nat} (h : o < L.length) :
    wordOfBytes .W8 ((L.drop o).take 1) = L[o] := by
  rw [take1_of_lt h, wob8_mt]

/-- The frame's 48 bytes below the entry's `rsp` `r + 40`: the three saved words, the locals, the call's return
slot and the callees' empty grant. -/
theorem grant_frame_mt (r : BitVec 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 48) 48 =
      memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗
        (memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 0) 0))))) := by
  rw [region_top_split (n := 8) (by lia) (by lia), show 48 - 8 = 40 by lia,
    show r + 40#64 - BitVec.ofNat 64 8 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r + 32#64) (n := 8) (by lia) (by lia), show 40 - 8 = 32 by lia,
    show r + 32#64 - BitVec.ofNat 64 8 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r + 24#64) (n := 8) (by lia) (by lia), show 32 - 8 = 24 by lia,
    show r + 24#64 - BitVec.ofNat 64 8 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r + 16#64) (n := 8) (by lia) (by lia), show 24 - 8 = 16 by lia,
    show r + 16#64 - BitVec.ofNat 64 8 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r + 8#64) (n := 8) (by lia) (by lia), show 16 - 8 = 8 by lia,
    show r + 8#64 - BitVec.ofNat 64 8 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    memRegion_zero, sepConj_emp]

variable [XHost]

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 40`): its empty grant and the
return cell lie in the entry's grant of 48. -/
theorem stk_call_mt {r tr : BitVec 64} (hsp : tr = r + 40#64) (hstk : StackAt 48 tr) : StackAt 0 (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 0 = r + 40#64 - BitVec.ofNat 64 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

/-- The give-up of `pg_meta`. -/
theorem meta_give_mt {x : MArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    metaC.Outcome 48 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_meta`'s end. -/
theorem meta_end_mt {x : MArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {a : Int64}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    metaC.Outcome 48 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, kept_trans_mt hkept hends.2.2.2.2⟩,
    hm⟩

/-- A return of `pg_meta`: what the contract's outcome asks, from the cut's memory at its `rsp` `r`. -/
theorem meta_ret_mt {x : MArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {r : BitVec 64}
    {bs : List (BitVec 8)} (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : MetaRes x st.regs.rdx.toBitVec) (hbs : bs.length = x.cap)
    (hm : st.dmem ⊨ CutMem_mt x R ra t bs r) :
    metaC.Outcome 48 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [hr, grant_frame_mt r]
  simp only [metaC, XCells, MachineData.noMem]
  simp only [CutMem_mt] at hm
  refine Satisfies.mono ?_ hm
  simp only [sepConj_assoc]
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (entails_refl _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _) ?_)))))))
  refine sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _)
    (sepConj_mono ?_ (entails_refl _))))
  have := pointsToBytes_memRegion x.B bs
  rwa [hbs] at this

/-- A load inside the bytes `a ↦ₛ bs` (the explicit stack), at an address written as the rule computes it. -/
theorem wpS_rdb_mt {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {bs : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ₛ bs) ∗ F) (hb : o + w.bytes ≤ bs.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((bs.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (haddr ▸ MemRd.of_bytes_at hM hb)

/-- A store inside the bytes `a ↦ₛ bs`. -/
theorem wpS_wrb_mt {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {bs : List (BitVec 8)} (o : Nat) (w : Width)
    (v : w.type) (hM : M ⊢ (a ↦ₛ bs) ∗ F) (hb : o + w.bytes ≤ bs.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemWr (Satisfies M) addr w v
        (Satisfies ((a ↦ₛ replaceWindow bs o w.bytes (bytesW w v)) ∗ F)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (haddr ▸ MemWr.of_bytes_at hM hb)

theorem addr_m1_mt (b : BitVec 64) (n : Nat) : b + BitVec.ofNat 64 (n + 1) - 1#64 = b + BitVec.ofNat 64 n := by
  rw [← addr_one_mt, BitVec.add_sub_cancel]

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

omit [XHost] in
theorem stk_acc_mt [XHost] {r tr : BitVec 64} (hsp : tr = r + 40#64) (hstk : StackAt 48 tr) :
    RdOK (r - 8#64) 56 ∧ WrOK (r - 8#64) 56 := by
  have e : tr - BitVec.ofNat 64 48 = r - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨h1, h2⟩ := hstk
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

omit [XHost] in
theorem lineInv_drop_mt {L : List (BitVec 8)} {i : Nat} (h : LineInv L) (hno : 0x0A#8 ∉ L.take i) :
    LineInv (L.drop i) := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi := cur_le_mt heL hno
  refine ⟨⟨eL - i, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show i + (eL - i) = eL by lia, heL]
  · rw [List.length_drop]; lia
  · rw [List.length_drop]; lia

omit [XHost] in
theorem sw32_eq_mt {a b : BitVec 8} (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  have ha := a.isLt; have hb := b.isLt
  exact BitVec.eq_of_toNat_eq (by lia)

omit [XHost] in
theorem sw32_lit_mt {a : BitVec 8} {n : Nat} (hn : n < 256) (h : a.setWidth 32 = BitVec.ofNat 32 n) :
    a = BitVec.ofNat 8 n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  have ha := a.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  lia

theorem byte_drop_mt {L : List (BitVec 8)} {e kk : Nat} (h : e + kk < L.length) :
    wordOfBytes Width.W8 (List.take 1 (List.drop kk (List.drop e L))) = L[e + kk] := by
  rw [byte_at_mt (by simp only [List.length_drop]; lia)]
  simp only [List.getElem_drop]

theorem ofNat_pred_mt (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have h := addr_m1_mt 0#64 n
  rwa [BitVec.zero_add, BitVec.zero_add] at h

theorem rd_drop_mt {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by lia)

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

theorem r_entry_mt {k : Nat} (hk : XInfixAt metaCode k) (x : MArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hS, hinv, hBl⟩, ⟨hrL, hrS, hrB, hwB⟩, hstk⟩ := hpre
  simp only [metaC, XCells] at hmem
  refine wpS_ent_mt (B := memRegion x.B x.cap ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 48#64) 48 ∗ (((x.p ↦ᵣ x.L) ∗ ((s.regs.r14.toBitVec + 680#64) ↦₆₄ x.B) ∗
      ((s.regs.r14.toBitVec + 688#64) ↦₆₄ x.lim)) ∗ R))) (by simp only [metaC, XCells]; rw [hS]; xent) ?_
  refine wpS_open_region (by simp only [MArgs.cap]; lia) (fun bs hbs => ?_)
  have hrS' : RdOK (s.regs.r14.toBitVec + 680#64) 16 := by rw [hS]; exact hrS
  have hrS8 : RdOK (s.regs.r14.toBitVec + 688#64) 8 := by
    have := hrS'.sub 8 8 (by lia)
    rwa [show s.regs.r14.toBitVec + 680#64 + BitVec.ofNat 64 8 = s.regs.r14.toBitVec + 688#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrS0 : RdOK (s.regs.r14.toBitVec + 680#64) 8 := hrS'.within (by simp)
  obtain ⟨hsr, hsw⟩ := hstk
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]; exact hrL.within (by obtain ⟨⟨e, he, hlen⟩, _⟩ := hinv; simp; lia)
  xrun hk
  refine wpS_rd_mt (a := x.p) (L := x.L) 0 .W8 (addr := s.regs.rdi.toBitVec) (by xent)
    (by obtain ⟨⟨e, he, hlen⟩, _⟩ := hinv; simp only [Width.bytes]; lia) (by rw [hdi]; simp) (fun r0 => ?_)
  xrun hk
  ·
    xend
    refine Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, ?_⟩
    have h1 := give_mem_mt hm
    xdrop_mt h1
  · rename_i hb
    obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv
    have h0 : 0 < x.L.length := by lia
    have hb0 : x.L[0] = 0x7B#8 := by
      rw [take1_of_lt (by lia)] at hb
      have := wob8_toNat x.L[0]
      rw [hb] at this
      exact BitVec.eq_of_toNat_eq this.symm
    obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
    xcut (.value 0 [] bs)
    · refine ⟨⟨?_, ?_, h13, h14, h15, hdf, hkept, rfl, rfl, ?_, by simp, ⟨⟨e, he, hlen⟩, hL64⟩, hBl, hbs, Nat.zero_le _,
        hrL, hrB, hwB, ?_⟩, by simp [stk_mt], vinv_entry_mt h0 hb0⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show s.regs.rdi.toBitVec = _
        rw [hdi]; simp
      · rw [← hsp]; exact ⟨hsr, hsw⟩
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
      rw [← hbx, ← hbp, ← h12, ← hS]
      have e1 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e3 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e4 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e5 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e6 : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2, e3, e4, e5, e6]
      xsep hm
    · lia

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

theorem r_after_mt {k : Nat} (hk : XInfixAt metaCode k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) (e : Nat) (fs : List Frame_mt) (v : Json)
    (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.after e fs v bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, ha⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨eL, heL, hlenL⟩, hL64⟩ := hinv'
  have hee : e ≤ eL := cur_le_mt heL hno
  obtain ⟨hsr, hsw⟩ := stk_acc_mt hsp hstk
  simp only [CutMem_mt] at hmem ⊢
  cases fs with
  | nil =>
    simp only [List.length_nil] at hbp
    xrun hk
    xend
    obtain ⟨kvs, hkvs⟩ := after_done_mt ha (by lia) hno
    refine meta_ret_mt (r := s.regs.rsp.toBitVec) (bs := bs) hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
      ⟨e, kvs, hbx, by lia, hno, hkvs⟩ hbs ?_
    simp only [CutMem_mt, memRegion_zero, emp_sepConj]
    xsep hm
  | cons f fs =>
    simp only [List.length_cons] at hdc hbp htk
    have hcap : x.cap < 2 ^ 64 := by simp only [MArgs.cap]; have := x.lim.isLt; lia
    have hd0 : s.regs.rbp.toBitVec ≠ 0#64 := by
      rw [hbp]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      lia
    xrun hk
    rw [lend_split_mt x.p x.L (j := e) (by lia)]
    xcallHe hws with (⟨x.p + BitVec.ofNat 64 e, x.L.drop e⟩ : LineArgs) (frame := F)
    case hd => lia
    case hmem =>
      simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨hbx, lineInv_drop_mt hinv hno⟩
    case hacc => exact rd_drop_mt hrL (by lia)
    case hstk => exact stk_call_mt hsp hstk
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨kk, hkk, hdx, -, hnoK, hsk⟩ := hres
      have hdx' : s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 e + BitVec.ofNat 64 kk := hdx
      have hkk' : kk < x.L.length - e := by have := hkk; simp only [List.length_drop] at this; exact this
      simp only [SkipWs.skipWsC]
      xrun hk
      refine wpS_rd_mt (a := x.p + BitVec.ofNat 64 e) (L := x.L.drop e) kk .W8 (addr := s'.regs.rdx.toBitVec)
        (by xent) (by simp only [Width.bytes, List.length_drop]; lia) hdx' (fun r1 => ?_)
      have hrd1 : RdOK s'.regs.rdx.toBitVec 1 := by
        rw [hdx', addr_add_mt]; exact hrL.sub (e + kk) 1 (by lia)
      have hkl : e + kk < x.L.length := by lia
      have hj : Json.skipWs (line (x.L.drop e)) = line (x.L.drop (e + kk)) :=
        hsk.symm.trans (lineAt_drop_mt (by lia) hnoK)
      have hno' : 0x0A#8 ∉ x.L.take (e + kk) := nolf_add_mt hno hnoK
      have htk' : bs.take (fs.length + 1) = stk_mt fs ++ [f.close] := by rw [htk, stk_cons_mt]
      have htop : bs[fs.length]'(by lia) = f.close := top_mt htk' (stk_length_mt fs) (by lia)
      xrun hk
      · rename_i hc
        rw [byte_drop_mt hkl] at hc
        have hc' := sw32_lit_mt (by decide) hc
        xcut (.comma e (e + kk) f fs v bs)
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, hbp, ?_, hno', hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
            htk, ha, hj, ?_⟩
          · show s'.regs.rdx.toBitVec = _
            rw [hdx', addr_add_mt]
          · rw [List.getElem?_eq_getElem hkl, hc']
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
          rw [lend_split_mt x.p x.L (j := e) (by lia)]
          xsep hm
        · lia
      · rename_i hne
        have hrd2 : RdOK (s.regs.r12.toBitVec + s.regs.rbp.toBitVec - 1#64) 1 := by
          rw [h12, hbp, addr_m1_mt]; exact hrB.sub fs.length 1 (by lia)
        refine wpS_rdb_mt (a := x.B) (bs := bs) fs.length .W8
          (addr := s.regs.r12.toBitVec + s.regs.rbp.toBitVec - 1#64) (by xent)
          (by simp only [Width.bytes]; lia) (by rw [h12, hbp, addr_m1_mt]) (fun r2 => ?_)
        have hb1 : wordOfBytes Width.W8 (List.take 1 (List.drop fs.length bs)) = f.close := by
          rw [byte_at_mt (by lia), htop]
        xrun hk
        · xend
          exact meta_give_mt h14 h15 rfl hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
        · rename_i hc
          rw [byte_drop_mt hkl, hb1] at hc
          have hc' := sw32_eq_mt hc
          xcut (.after (e + kk + 1) fs (f.add v) bs)
          · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, ?_, ?_, ?_, hinv, hBl, hbs, by lia, hrL, hrB,
              hwB, hstk⟩, pop_mt htk' (stk_length_mt fs), after_close_mt ha hj hkl hc'⟩
            · show s.regs.rbp.toBitVec - 1#64 = _
              rw [hbp, ofNat_pred_mt]
            · show s'.regs.rdx.toBitVec + 1#64 = _
              rw [hdx', addr_add_mt, addr_add_mt, ← Nat.add_assoc]
            · refine nolf_succ_mt hno' hkl ?_
              rw [hc']
              cases f <;> simp only [Frame_mt.close] <;> decide
          · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
            rw [lend_split_mt x.p x.L (j := e) (by lia)]
            xsep hm
          · lia

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

theorem val_isDigit_mt (b : BitVec 8) :
    Json.isDigit (UInt8.ofBitVec b) = decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
  unfold Json.isDigit
  simp [UInt8.le_iff_toNat_le]

theorem val_ult_mt {b : BitVec 8} {m c : Nat} (hm : m < 2 ^ 32) (hc : c < 256) :
    (BitVec.ofNat 32 m).ult (BitVec.setWidth 32 b - BitVec.ofNat 32 c) =
      decide (m < (b.toNat + (2 ^ 32 - c)) % 2 ^ 32) := by
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  congr 1
  apply propext
  constructor <;> intro h <;> lia

theorem val_dig19_mt {b : BitVec 8} (h : (8#32).ult (BitVec.setWidth 32 b - 49#32) = false) :
    Json.isDigit (UInt8.ofBitVec b) = true := by
  have hb := b.isLt
  rw [val_ult_mt (by decide) (by decide)] at h
  rw [val_isDigit_mt]
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  lia

theorem val_nondig_mt {b : BitVec 8} (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = true) :
    Json.isDigit (UInt8.ofBitVec b) = false := by
  have hb := b.isLt
  rw [val_ult_mt (by decide) (by decide)] at h
  rw [val_isDigit_mt]
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  lia

theorem val_w32_mt : (0x6c6c756e#32 : BitVec 32) =
    wordOfBytes .W32 (([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).map UInt8.toBitVec) := by decide

theorem val_w32t_mt : (0x65757274#32 : BitVec 32) =
    wordOfBytes .W32 (([0x74, 0x72, 0x75, 0x65] : List UInt8).map UInt8.toBitVec) := by decide

theorem val_w32f_mt : (0x65736c61#32 : BitVec 32) =
    wordOfBytes .W32 (([0x61, 0x6C, 0x73, 0x65] : List UInt8).map UInt8.toBitVec) := by decide

theorem r_value_mt {k : Nat} (hk : XInfixAt metaCode k) (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.value i fs bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, hv⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨eL, heL, hlenL⟩, hL64⟩ := hinv'
  have hie : i ≤ eL := cur_le_mt heL hno
  simp only [CutMem_mt] at hmem ⊢
  have hrd0 : RdOK s.regs.rbx.toBitVec 1 := by rw [hbx]; exact hrL.sub i 1 (by lia)
  xrun hk
  refine wpS_rd_mt (a := x.p) (L := x.L) i .W8 (addr := s.regs.rbx.toBitVec) (by xent)
    (by simp only [Width.bytes]; lia) hbx (fun r0 => ?_)
  have hil : i < x.L.length := by lia
  have hb0 : wordOfBytes Width.W8 (List.take 1 (List.drop i x.L)) = x.L[i] := byte_at_mt hil
  xrun hk
  ·
    rename_i hc
    rw [hb0] at hc
    have hc' := sw32_lit_mt (by decide) hc
    xcut (.str i fs bs)
    · exact ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
        htk, hv, by rw [List.getElem?_eq_getElem hil, hc']⟩
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
    · lia
  ·
    rename_i hc
    rw [hb0] at hc
    have hc' := sw32_lit_mt (by decide) hc
    xcut (.obj i fs bs)
    · exact ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
        htk, hv, by rw [List.getElem?_eq_getElem hil, hc']⟩
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
    · lia
  ·
    rename_i hc
    rw [hb0] at hc
    have hc' := sw32_lit_mt (by decide) hc
    xcut (.arr i fs bs)
    · exact ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
        htk, hv, by rw [List.getElem?_eq_getElem hil, hc']⟩
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
    · lia
  ·
    rename_i hc
    rw [hb0] at hc
    have hc' := sw32_lit_mt (by decide) hc
    have hil1 : i + 1 < x.L.length := by lia
    have hb1 : wordOfBytes Width.W8 (List.take 1 (List.drop (i + 1) x.L)) = x.L[i + 1] := byte_at_mt hil1
    have hno1 : 0x0A#8 ∉ x.L.take (i + 1) := nolf_succ_mt hno hil (by rw [hc']; decide)
    have hneg : i + 1 = i ∨ (i + 1 = i + 1 ∧ x.L[i]? = some 0x2D#8) :=
      Or.inr ⟨rfl, by rw [List.getElem?_eq_getElem hil, hc']⟩
    have hrd1 : RdOK (s.regs.rbx.toBitVec + 1#64) 1 := by
      rw [hbx, addr_one_mt]; exact hrL.sub (i + 1) 1 (by lia)
    refine wpS_rd_mt (a := x.p) (L := x.L) (i + 1) .W8 (addr := s.regs.rbx.toBitVec + 1#64) (by xent)
      (by simp only [Width.bytes]; lia) (by rw [hbx, addr_one_mt]) (fun r1 => ?_)
    xrun hk
    · xend; exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
    · rename_i h48 hult
      rw [hb1] at h48 hult
      have hd := val_dig19_mt hult
      xcut (.digits i (i + 1) (i + 1) fs bs)
      · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno1, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
          htk, hv, Or.inr ⟨rfl, by rw [List.getElem?_eq_getElem hil, hc']⟩, Nat.le_refl _, ?_, ?_⟩
        · show s.regs.rbx.toBitVec + 1#64 = _
          rw [hbx, addr_one_mt]
        · intro j hj h1 h2
          obtain rfl : j = i + 1 := by lia
          exact hd
        · rw [List.getElem?_eq_getElem hil1]
          intro h
          rw [Option.some.inj h] at h48
          exact absurd h48 (by decide)
      · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
      · lia
    · rename_i h48
      rw [hb1] at h48
      have h48' := sw32_lit_mt (by decide) h48
      have hil2 : i + 2 < x.L.length := by lia
      have hb2 : wordOfBytes Width.W8 (List.take 1 (List.drop (i + 2) x.L)) = x.L[i + 2] := byte_at_mt hil2
      have hrd2 : RdOK (s.regs.rbx.toBitVec + 2#64) 1 := by
        rw [hbx, addr_add_mt]; exact hrL.sub (i + 2) 1 (by lia)
      refine wpS_rd_mt (a := x.p) (L := x.L) (i + 2) .W8 (addr := s.regs.rbx.toBitVec + 2#64) (by xent)
        (by simp only [Width.bytes]; lia) (by rw [hbx, addr_add_mt]) (fun r2 => ?_)
      xrun hk
      · xend; exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
      · rename_i hnd
        rw [hb2] at hnd
        have hnd' := val_nondig_mt hnd
        obtain ⟨n, hn⟩ := vinv_num_mt (c := i + 1) hv hneg (Nat.le_refl _) (by lia)
          (fun j hj h1 h2 => by obtain rfl : j = i + 1 := by lia
                                rw [h48']; decide)
          (fun _ => rfl) hnd'
        have hno2 : 0x0A#8 ∉ x.L.take (i + 1 + 1) := nolf_succ_mt hno1 hil1 (by rw [h48']; decide)
        xcut (.after (i + 1 + 1) fs (.num n) bs)
        · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno2, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩, htk, hn⟩
          show s.regs.rbx.toBitVec + 2#64 = _
          rw [hbx, addr_add_mt]
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
        · lia
  ·
    have hrd4 : RdOK s.regs.rbx.toBitVec 4 := by rw [hbx]; exact hrL.sub i 4 (by lia)
    refine wpS_rd_mt (a := x.p) (L := x.L) i .W32 (addr := s.regs.rbx.toBitVec) (by xent)
      (by simp only [Width.bytes]; lia) hbx (fun r1 => ?_)
    xrun hk
    · xend; exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
    · rename_i hw
      have hbytes : bytesU ((x.L.drop i).take 4) = [0x6E, 0x75, 0x6C, 0x6C] :=
        wob_eq_mt (by simp only [List.length_take, List.length_drop, Width.bytes]; lia) rfl (hw.trans val_w32_mt)
      have ha := vinv_lit_mt hv (by lia) hbytes (by decide) parseValue_null_mt
      have hno4 : 0x0A#8 ∉ x.L.take (i + 4) := nolf_add_mt hno (nolf_of_bytesU_mt (by rw [hbytes]; decide))
      xcut (.after (i + 4) fs .null bs)
      · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno4, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩, htk, ha⟩
        show s.regs.rbx.toBitVec + 4#64 = _
        rw [hbx, addr_add_mt]
      · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
      · lia
  ·
    have hrd4 : RdOK s.regs.rbx.toBitVec 4 := by rw [hbx]; exact hrL.sub i 4 (by lia)
    refine wpS_rd_mt (a := x.p) (L := x.L) i .W32 (addr := s.regs.rbx.toBitVec) (by xent)
      (by simp only [Width.bytes]; lia) hbx (fun r1 => ?_)
    xrun hk
    · xend; exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
    · rename_i hw
      have hbytes : bytesU ((x.L.drop i).take 4) = [0x74, 0x72, 0x75, 0x65] :=
        wob_eq_mt (by simp only [List.length_take, List.length_drop, Width.bytes]; lia) rfl (hw.trans val_w32t_mt)
      have ha := vinv_lit_mt hv (by lia) hbytes (by decide) parseValue_true_mt
      have hno4 : 0x0A#8 ∉ x.L.take (i + 4) := nolf_add_mt hno (nolf_of_bytesU_mt (by rw [hbytes]; decide))
      xcut (.after (i + 4) fs (.bool true) bs)
      · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno4, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩, htk, ha⟩
        show s.regs.rbx.toBitVec + 4#64 = _
        rw [hbx, addr_add_mt]
      · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
      · lia
  ·
    rename_i hc
    rw [hb0] at hc
    have hc' := sw32_lit_mt (by decide) hc
    have hrd4 : RdOK (s.regs.rbx.toBitVec + 1#64) 4 := by
      rw [hbx, addr_one_mt]; exact hrL.sub (i + 1) 4 (by lia)
    refine wpS_rd_mt (a := x.p) (L := x.L) (i + 1) .W32 (addr := s.regs.rbx.toBitVec + 1#64) (by xent)
      (by simp only [Width.bytes]; lia) (by rw [hbx, addr_one_mt]) (fun r1 => ?_)
    xrun hk
    · xend; exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
    · rename_i hw
      have hbytes4 : bytesU ((x.L.drop (i + 1)).take 4) = [0x61, 0x6C, 0x73, 0x65] :=
        wob_eq_mt (by simp only [List.length_take, List.length_drop, Width.bytes]; lia) rfl (hw.trans val_w32f_mt)
      have hbytes : bytesU ((x.L.drop i).take (4 + 1)) = [0x66, 0x61, 0x6C, 0x73, 0x65] := by
        have h := win_cons_mt hil hbytes4
        rw [hc'] at h
        exact h
      have ha := vinv_lit_mt hv (by lia) hbytes (by decide) parseValue_false_mt
      have hno5 : 0x0A#8 ∉ x.L.take (i + (4 + 1)) := nolf_add_mt hno (nolf_of_bytesU_mt (by rw [hbytes]; decide))
      xcut (.after (i + (4 + 1)) fs (.bool false) bs)
      · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno5, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩, htk, ha⟩
        show s.regs.rbx.toBitVec + 5#64 = _
        rw [hbx, addr_add_mt]
      · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
      · lia
  ·
    xend; exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
  ·
    rename_i h48 hult
    rw [hb0] at h48 hult
    have hd := val_dig19_mt hult
    xcut (.digits i i i fs bs)
    · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
        htk, hv, Or.inl rfl, Nat.le_refl _, ?_, ?_⟩
      · intro j hj h1 h2
        obtain rfl : j = i := by lia
        exact hd
      · rw [List.getElem?_eq_getElem hil]
        intro h
        rw [Option.some.inj h] at h48
        exact absurd h48 (by decide)
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
    · lia
  ·
    rename_i h48
    rw [hb0] at h48
    have h48' := sw32_lit_mt (by decide) h48
    have hil1 : i + 1 < x.L.length := by lia
    have hb1 : wordOfBytes Width.W8 (List.take 1 (List.drop (i + 1) x.L)) = x.L[i + 1] := byte_at_mt hil1
    have hrd1 : RdOK (s.regs.rbx.toBitVec + 1#64) 1 := by
      rw [hbx, addr_one_mt]; exact hrL.sub (i + 1) 1 (by lia)
    refine wpS_rd_mt (a := x.p) (L := x.L) (i + 1) .W8 (addr := s.regs.rbx.toBitVec + 1#64) (by xent)
      (by simp only [Width.bytes]; lia) (by rw [hbx, addr_one_mt]) (fun r1 => ?_)
    xrun hk
    · xend; exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
    · rename_i hnd
      rw [hb1] at hnd
      have hnd' := val_nondig_mt hnd
      obtain ⟨n, hn⟩ := vinv_num_mt (c := i) hv (Or.inl rfl) (Nat.le_refl _) (by lia)
        (fun j hj h1 h2 => by obtain rfl : j = i := by lia
                              rw [h48']; decide)
        (fun _ => rfl) hnd'
      have hno1 : 0x0A#8 ∉ x.L.take (i + 1) := nolf_succ_mt hno hil (by rw [h48']; decide)
      xcut (.after (i + 1) fs (.num n) bs)
      · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno1, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩, htk, hn⟩
        show s.regs.rbx.toBitVec + 1#64 = _
        rw [hbx, addr_one_mt]
      · simp only [CutMem_mt, memRegion_zero, emp_sepConj]; xsep hm
      · lia

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

omit [XHost] in
theorem ds_isDigit_mt (b : BitVec 8) :
    Json.isDigit (UInt8.ofBitVec b) = decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
  have hb := b.isLt
  unfold Json.isDigit
  by_cases h1 : 48 ≤ b.toNat <;> by_cases h2 : b.toNat ≤ 57 <;>
    simp [h1, h2, UInt8.le_iff_toNat_le, UInt8.toNat_ofBitVec] <;> lia

omit [XHost] in
/-- `subl $48; cmpl $9; jbe`: the unsigned test `9 < b - 48` is "not a digit". -/
theorem ds_ult_mt (b : BitVec 8) :
    (9#32).ult (BitVec.setWidth 32 b - 48#32) = !Json.isDigit (UInt8.ofBitVec b) := by
  rw [ds_isDigit_mt]
  have hb := b.isLt
  by_cases h1 : 48 ≤ b.toNat <;> by_cases h2 : b.toNat ≤ 57 <;>
    simp [h1, h2, BitVec.ult, BitVec.toNat_sub, BitVec.toNat_setWidth] <;> lia

omit [XHost] in
theorem ds_dig_mt {b : BitVec 8} (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = false) :
    Json.isDigit (UInt8.ofBitVec b) = true := by
  rw [ds_ult_mt] at h; simpa using h

omit [XHost] in
theorem ds_nondig_mt {b : BitVec 8} (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = true) :
    Json.isDigit (UInt8.ofBitVec b) = false := by
  rw [ds_ult_mt] at h; simpa using h

theorem r_digits_mt {k : Nat} (hk : XInfixAt metaCode k) (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (s0 c0 c : Nat) (fs : List Frame_mt) (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.digits s0 c0 c fs bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, hv, hneg, hc, hd, hz⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨eL, heL, hlenL⟩, hL64⟩ := hinv'
  have hce : c ≤ eL := cur_le_mt heL hno
  have hcl : c < eL := by
    rcases Nat.lt_or_ge c eL with h | h
    · exact h
    · exfalso
      have hceq : c = eL := by lia
      have hcL : c < x.L.length := by lia
      have := hd c hcL hc (Nat.le_refl _)
      have hLc : x.L[c] = 0x0A#8 := by
        have h1 : x.L[c]? = some 0x0A#8 := by rw [hceq]; exact heL
        rw [List.getElem?_eq_getElem hcL] at h1
        exact Option.some.inj h1
      rw [hLc] at this
      exact absurd this (by decide)
  simp only [CutMem_mt] at hmem ⊢
  have hrd : RdOK (s.regs.rbx.toBitVec + 1#64) 1 := by
    rw [hbx, addr_one_mt]; exact hrL.sub (c + 1) 1 (by lia)
  xrun hk
  refine wpS_rd_mt (a := x.p) (L := x.L) (c + 1) .W8 (addr := s.regs.rbx.toBitVec + 1#64) (by xent)
    (by simp only [Width.bytes]; lia) (by rw [hbx, addr_one_mt]) (fun r0 => ?_)
  have hcL : c < x.L.length := by lia
  have hc1 : c + 1 < x.L.length := by lia
  have hnc : x.L[c] ≠ 0x0A#8 := by
    intro h
    have := hd c hcL hc (Nat.le_refl _)
    rw [h] at this
    exact absurd this (by decide)
  have hno' : 0x0A#8 ∉ x.L.take (c + 1) := nolf_succ_mt hno hcL hnc
  have hb1 : wordOfBytes Width.W8 (List.take 1 (List.drop (c + 1) x.L)) = x.L[c + 1] := byte_at_mt hc1
  xrun hk
  · rename_i hdig
    rw [hb1] at hdig
    have hdig' := ds_dig_mt hdig
    xcut (.digits s0 c0 (c + 1) fs bs)
    · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno', hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
        htk, hv, hneg, by lia, ?_, hz⟩
      · show s.regs.rbx.toBitVec + 1#64 = _
        rw [hbx, addr_one_mt]
      · intro j hj h1 h2
        rcases Nat.lt_or_ge j (c + 1) with h3 | h3
        · exact hd j hj h1 (by lia)
        · have hjc : j = c + 1 := by lia
          subst hjc
          exact hdig'
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
      xsep hm
    · lia
  · rename_i hdig
    rw [hb1] at hdig
    have hnd := ds_nondig_mt hdig
    obtain ⟨n, hn⟩ := vinv_num_mt hv hneg hc hc1 hd (fun h => absurd h hz) hnd
    xcut (.after (c + 1) fs (.num n) bs)
    · refine ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, ?_, hno', hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
        htk, hn⟩
      show s.regs.rbx.toBitVec + 1#64 = _
      rw [hbx, addr_one_mt]
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
      xsep hm
    · lia

theorem r_str_mt {k : Nat} (hk : XInfixAt metaCode k)
    (hsk : skC.Meets 0 (Kraken.Labels.label! "pg_skip_str"))
    (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.str i fs bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, hv, hq⟩ := hpre
  have hi : i < x.L.length := by
    rcases Nat.lt_or_ge i x.L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hq; exact absurd hq (by simp)
  have hb : x.L[i] = 0x22#8 := by
    rw [List.getElem?_eq_getElem hi] at hq; exact Option.some.inj hq
  have hno1 : 0x0A#8 ∉ x.L.take (i + 1) := nolf_succ_mt hno hi (by rw [hb]; decide)
  obtain ⟨hsr, hsw⟩ := stk_acc_mt hsp hstk
  simp only [CutMem_mt] at hmem ⊢
  xrun hk
  rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
  xcallHe hsk with (⟨x.p + BitVec.ofNat 64 (i + 1), x.L.drop (i + 1)⟩ : LineArgs) (frame := F)
  case hd => lia
  case hmem =>
    simp only [skC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_mt hinv hno1⟩
    show s.regs.rbx.toBitVec + 1#64 = _
    rw [hbx, addr_one_mt]
  case hacc => exact rd_drop_mt hrL (by lia)
  case hstk => exact stk_call_mt hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (meta_end_mt h14 h15 hkept hends (by have h1 := hm'; xdrop_mt h1)))
  case hret =>
    intro s' hres
    obtain ⟨n, str, hdx, hnl, hnoN, hps⟩ := hres
    have hdx' : s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (i + 1) + BitVec.ofNat 64 n := hdx
    have hnl' : n ≤ x.L.length - (i + 1) := by have := hnl; simp only [List.length_drop] at this; exact this
    simp only [skC]
    xrun hk
    xcut (.after (i + 1 + n) fs (.str str) bs)
    · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, hbp, ?_, nolf_add_mt hno1 hnoN, hinv, hBl, hbs, hdc, hrL,
        hrB, hwB, hstk⟩, htk, vinv_str_mt hv hi hb (by lia) hnoN hps⟩
      show s'.regs.rdx.toBitVec = _
      rw [hdx', addr_add_mt]
    · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
      rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
      xsep hm
    · lia

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

omit [XHost] in
theorem ao_succ_mt (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  have h := addr_one_mt 0#64 n
  rwa [BitVec.zero_add, BitVec.zero_add] at h

omit [XHost] in
theorem ao_room_mt {x : MArgs} {n : Nat} (hBl : x.B.toNat ≤ x.lim.toNat) (hn : n ≤ x.cap)
    (hlt : (BitVec.ofNat 64 n).ult (x.lim - x.B) = true) : n < x.cap := by
  have h1 := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp hlt)
  have hcap : x.cap < 2 ^ 64 := by simp only [MArgs.cap]; have := x.lim.isLt; lia
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hBl)] at h1
  simp only [MArgs.cap] at hn hcap ⊢
  rw [Nat.mod_eq_of_lt (by lia)] at h1
  lia

theorem r_arr_mt {k : Nat} (hk : XInfixAt metaCode k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.arr i fs bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, hv, hbi⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨eL, heL, hlenL⟩, hL64⟩ := hinv'
  have hcap : x.cap < 2 ^ 64 := by simp only [MArgs.cap]; have := x.lim.isLt; lia
  obtain ⟨hsr, hsw⟩ := stk_acc_mt hsp hstk
  simp only [CutMem_mt] at hmem ⊢
  have hi : i ≤ eL := cur_le_mt heL hno
  have hil : i < x.L.length := by lia
  have hbi' : x.L[i] = 0x5B#8 := by
    rw [List.getElem?_eq_getElem hil] at hbi; exact Option.some.inj hbi
  xrun hk
  · xend
    exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
  · rename_i hlt
    have hdl : fs.length < x.cap := ao_room_mt hBl hdc (by rw [← hbp]; exact hlt)
    have hwr : WrOK (s.regs.r12.toBitVec + s.regs.rbp.toBitVec) 1 := by
      rw [h12, hbp]; exact hwB.sub fs.length 1 (by lia)
    refine wpS_wrb_mt (a := x.B) (bs := bs) fs.length .W8 (93#8 : BitVec 8)
      (addr := s.regs.r12.toBitVec + s.regs.rbp.toBitVec) (by xent)
      (by simp only [Width.bytes]; lia) (by rw [h12, hbp]) (fun w1 => ?_)
    have hno1 : 0x0A#8 ∉ x.L.take (i + 1) := nolf_succ_mt hno hil (by rw [hbi']; decide)
    xrun hk
    rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
    xcallHe hws with (⟨x.p + BitVec.ofNat 64 (i + 1), x.L.drop (i + 1)⟩ : LineArgs) (frame := Fc)
    case hd => lia
    case hmem =>
      simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, lineInv_drop_mt hinv hno1⟩
      show s.regs.rbx.toBitVec + 1#64 = _
      rw [hbx, addr_one_mt]
    case hacc => exact rd_drop_mt hrL (by lia)
    case hstk => exact stk_call_mt hsp hstk
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨kk, hkk, hdx, -, hnoK, hsk⟩ := hres
      have hdx' : s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (i + 1) + BitVec.ofNat 64 kk := hdx
      have hkk' : kk < x.L.length - (i + 1) := by have := hkk; simp only [List.length_drop] at this; exact this
      simp only [SkipWs.skipWsC]
      xrun hk
      refine wpS_rd_mt (a := x.p + BitVec.ofNat 64 (i + 1)) (L := x.L.drop (i + 1)) kk .W8
        (addr := s'.regs.rdx.toBitVec)
        (by xent) (by simp only [Width.bytes, List.length_drop]; lia) hdx' (fun r1 => ?_)
      have hrd1 : RdOK s'.regs.rdx.toBitVec 1 := by
        rw [hdx', addr_add_mt]; exact hrL.sub (i + 1 + kk) 1 (by lia)
      have hkl : i + 1 + kk < x.L.length := by lia
      have hj : Json.skipWs (line (x.L.drop (i + 1))) = line (x.L.drop (i + 1 + kk)) :=
        hsk.symm.trans (lineAt_drop_mt (by lia) hnoK)
      have hno' : 0x0A#8 ∉ x.L.take (i + 1 + kk) := nolf_add_mt hno1 hnoK
      have hpush : (replaceWindow bs fs.length 1 [93#8]).take (fs.length + 1) = stk_mt (.arr [] :: fs) := by
        rw [stk_cons_mt]; exact push_mt (by lia) htk 93#8
      have hlen' : (replaceWindow bs fs.length 1 [93#8]).length = x.cap := by
        rw [replace_len_mt (by lia), hbs]
      rw [bytesW8_mt]
      xrun hk
      · rename_i hc
        have hc' : x.L[i + 1 + kk] ≠ 0x5D#8 := by
          intro h; rw [byte_drop_mt hkl, h] at hc; exact absurd hc (by decide)
        xcut (.value (i + 1 + kk) (.arr [] :: fs) (replaceWindow bs fs.length 1 [93#8]))
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, ?_, ?_, hno', hinv, hBl, hlen', by simp only [List.length_cons]; lia,
            hrL, hrB, hwB, hstk⟩, hpush, vinv_arr_open_mt hv hil hbi' hj hkl hc'⟩
          · show s.regs.rbp.toBitVec + 1#64 = BitVec.ofNat 64 (fs.length + 1)
            rw [hbp, ao_succ_mt]
          · show s'.regs.rdx.toBitVec = _
            rw [hdx', addr_add_mt]
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
          rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
          xsep hm
        · lia
      · rename_i hc
        rw [byte_drop_mt hkl] at hc
        xcut (.after (i + 1 + kk + 1) fs (.arr []) (replaceWindow bs fs.length 1 [93#8]))
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, hbp, ?_, ?_, hinv, hBl, hlen', by lia,
            hrL, hrB, hwB, hstk⟩, pop_mt (b := 93#8) (by rw [hpush, stk_cons_mt]; rfl) (stk_length_mt fs), vinv_arr_close_mt hv hil hbi' hj hkl hc⟩
          · show s'.regs.rdx.toBitVec + 1#64 = _
            rw [hdx', addr_add_mt, addr_add_mt, ← Nat.add_assoc]
          · exact nolf_succ_mt hno' hkl (by rw [hc]; decide)
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
          rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
          xsep hm
        · lia

theorem r_obj_mt {k : Nat} (hk : XInfixAt metaCode k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (fs : List Frame_mt) (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.obj i fs bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, hv, hbi⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨eL, heL, hlenL⟩, hL64⟩ := hinv'
  have hcap : x.cap < 2 ^ 64 := by simp only [MArgs.cap]; have := x.lim.isLt; lia
  obtain ⟨hsr, hsw⟩ := stk_acc_mt hsp hstk
  simp only [CutMem_mt] at hmem ⊢
  have hi : i ≤ eL := cur_le_mt heL hno
  have hil : i < x.L.length := by lia
  have hbi' : x.L[i] = 0x7B#8 := by
    rw [List.getElem?_eq_getElem hil] at hbi; exact Option.some.inj hbi
  xrun hk
  · xend
    exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
  · rename_i hlt
    have hdl : fs.length < x.cap := ao_room_mt hBl hdc (by rw [← hbp]; exact hlt)
    have hwr : WrOK (s.regs.r12.toBitVec + s.regs.rbp.toBitVec) 1 := by
      rw [h12, hbp]; exact hwB.sub fs.length 1 (by lia)
    refine wpS_wrb_mt (a := x.B) (bs := bs) fs.length .W8 (125#8 : BitVec 8)
      (addr := s.regs.r12.toBitVec + s.regs.rbp.toBitVec) (by xent)
      (by simp only [Width.bytes]; lia) (by rw [h12, hbp]) (fun w1 => ?_)
    have hno1 : 0x0A#8 ∉ x.L.take (i + 1) := nolf_succ_mt hno hil (by rw [hbi']; decide)
    xrun hk
    rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
    xcallHe hws with (⟨x.p + BitVec.ofNat 64 (i + 1), x.L.drop (i + 1)⟩ : LineArgs) (frame := Fc)
    case hd => lia
    case hmem =>
      simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, lineInv_drop_mt hinv hno1⟩
      show s.regs.rbx.toBitVec + 1#64 = _
      rw [hbx, addr_one_mt]
    case hacc => exact rd_drop_mt hrL (by lia)
    case hstk => exact stk_call_mt hsp hstk
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨kk, hkk, hdx, -, hnoK, hsk⟩ := hres
      have hdx' : s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (i + 1) + BitVec.ofNat 64 kk := hdx
      have hkk' : kk < x.L.length - (i + 1) := by have := hkk; simp only [List.length_drop] at this; exact this
      simp only [SkipWs.skipWsC]
      xrun hk
      refine wpS_rd_mt (a := x.p + BitVec.ofNat 64 (i + 1)) (L := x.L.drop (i + 1)) kk .W8
        (addr := s'.regs.rdx.toBitVec)
        (by xent) (by simp only [Width.bytes, List.length_drop]; lia) hdx' (fun r1 => ?_)
      have hrd1 : RdOK s'.regs.rdx.toBitVec 1 := by
        rw [hdx', addr_add_mt]; exact hrL.sub (i + 1 + kk) 1 (by lia)
      have hkl : i + 1 + kk < x.L.length := by lia
      have hj : Json.skipWs (line (x.L.drop (i + 1))) = line (x.L.drop (i + 1 + kk)) :=
        hsk.symm.trans (lineAt_drop_mt (by lia) hnoK)
      have hno' : 0x0A#8 ∉ x.L.take (i + 1 + kk) := nolf_add_mt hno1 hnoK
      have hpush : (replaceWindow bs fs.length 1 [125#8]).take (fs.length + 1) = stk_mt fs ++ [125#8] :=
        push_mt (by lia) htk 125#8
      have hlen' : (replaceWindow bs fs.length 1 [125#8]).length = x.cap := by
        rw [replace_len_mt (by lia), hbs]
      rw [bytesW8_mt]
      xrun hk
      · rename_i hc
        have hc' : x.L[i + 1 + kk] ≠ 0x7D#8 := by
          intro h; rw [byte_drop_mt hkl, h] at hc; exact absurd hc (by decide)
        xcut (.member (i + 1 + kk) [] fs (replaceWindow bs fs.length 1 [125#8]))
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, ?_, ?_, hno', hinv, hBl, hlen', by lia,
            hrL, hrB, hwB, hstk⟩, hpush, vinv_obj_open_mt hv hil hbi' hj hkl hc'⟩
          · show s.regs.rbp.toBitVec + 1#64 = BitVec.ofNat 64 (fs.length + 1)
            rw [hbp, ao_succ_mt]
          · show s'.regs.rdx.toBitVec = _
            rw [hdx', addr_add_mt]
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
          rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
          xsep hm
        · lia
      · rename_i hc
        rw [byte_drop_mt hkl] at hc
        xcut (.after (i + 1 + kk + 1) fs (.obj []) (replaceWindow bs fs.length 1 [125#8]))
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, hbp, ?_, ?_, hinv, hBl, hlen', by lia,
            hrL, hrB, hwB, hstk⟩, pop_mt hpush (stk_length_mt fs), vinv_obj_close_mt hv hil hbi' hj hkl hc⟩
          · show s'.regs.rdx.toBitVec + 1#64 = _
            rw [hdx', addr_add_mt, addr_add_mt, ← Nat.add_assoc]
          · exact nolf_succ_mt hno' hkl (by rw [hc]; decide)
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
          rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
          xsep hm
        · lia

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

omit [XHost] in
theorem mc_lt_of_some_mt {L : List (BitVec 8)} {j : Nat} {b : BitVec 8} (h : L[j]? = some b) :
    j < L.length := by
  rcases Nat.lt_or_ge j L.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

omit [XHost] in
theorem mc_get_of_some_mt {L : List (BitVec 8)} {j : Nat} {b : BitVec 8} (hj : j < L.length)
    (h : L[j]? = some b) : L[j] = b := by
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

omit [XHost] in
/-- The lend from `j` on, split again at `k`. -/
theorem mc_split_mt (a : BitVec 64) (L : List (BitVec 8)) {j k : Nat} (hjk : j ≤ k) (hk : k ≤ L.length) :
    ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) =
      ((a + BitVec.ofNat 64 j) ↦ᵣ (L.drop j).take (k - j)) ∗ ((a + BitVec.ofNat 64 k) ↦ᵣ L.drop k) := by
  have e1 : (L.drop j).drop (k - j) = L.drop k := by rw [List.drop_drop]; congr 1; lia
  have e2 : a + BitVec.ofNat 64 j + BitVec.ofNat 64 (k - j) = a + BitVec.ofNat 64 k := by
    rw [addr_add_mt]; congr 2; lia
  rw [lend_split_mt (a + BitVec.ofNat 64 j) (L.drop j) (j := k - j) (by rw [List.length_drop]; lia), e1, e2]

theorem r_comma_mt {k : Nat} (hk : XInfixAt metaCode k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) (e j : Nat) (f : Frame_mt) (fs : List Frame_mt) (v : Json)
    (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.comma e j f fs v bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, ha, hj, hcj⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨eL, heL, hlenL⟩, hL64⟩ := hinv'
  have hjl : j < x.L.length := mc_lt_of_some_mt hcj
  have hcj' : x.L[j] = 0x2C#8 := mc_get_of_some_mt hjl hcj
  have hno1 : 0x0A#8 ∉ x.L.take (j + 1) := nolf_succ_mt hno hjl (by rw [hcj']; decide)
  have hje : j + 1 ≤ eL := cur_le_mt heL hno1
  obtain ⟨hsr, hsw⟩ := stk_acc_mt hsp hstk
  simp only [CutMem_mt] at hmem ⊢
  have hcap : x.cap < 2 ^ 64 := by simp only [MArgs.cap]; have := x.lim.isLt; lia
  have htk' : bs.take (fs.length + 1) = stk_mt fs ++ [f.close] := by rw [htk, stk_cons_mt]
  have htop : bs[fs.length]'(by lia) = f.close := top_mt htk' (stk_length_mt fs) (by lia)
  xrun hk
  rw [lend_split_mt x.p x.L (j := j + 1) (by lia)]
  xcallHe hws with (⟨x.p + BitVec.ofNat 64 (j + 1), x.L.drop (j + 1)⟩ : LineArgs) (frame := F)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
      emp_sepConj]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_mt hinv hno1⟩
    show s.regs.rbx.toBitVec + 1#64 = _
    rw [hbx, addr_one_mt]
  case hacc => exact rd_drop_mt hrL (by lia)
  case hstk => exact stk_call_mt hsp hstk
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨kk, hkk, hdx, -, hnoK, hsk⟩ := hres
    have hdx' : s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (j + 1) + BitVec.ofNat 64 kk := hdx
    have hkk' : kk < x.L.length - (j + 1) := by have := hkk; simp only [List.length_drop] at this; exact this
    have hk2 : Json.skipWs (line (x.L.drop (j + 1))) = line (x.L.drop (j + 1 + kk)) :=
      hsk.symm.trans (lineAt_drop_mt (by lia) hnoK)
    have hno2 : 0x0A#8 ∉ x.L.take (j + 1 + kk) := nolf_add_mt hno1 hnoK
    have hrd2 : RdOK (s.regs.r12.toBitVec + s.regs.rbp.toBitVec - 1#64) 1 := by
      rw [h12, hbp, addr_m1_mt]; exact hrB.sub fs.length 1 (by lia)
    have hb1 : wordOfBytes Width.W8 (List.take 1 (List.drop fs.length bs)) = f.close := by
      rw [byte_at_mt (by lia), htop]
    simp only [SkipWs.skipWsC]
    xrun hk
    refine wpS_rdb_mt (a := x.B) (bs := bs) fs.length .W8
      (addr := s.regs.r12.toBitVec + s.regs.rbp.toBitVec - 1#64) (by xent)
      (by simp only [Width.bytes]; lia) (by rw [h12, hbp, addr_m1_mt]) (fun r2 => ?_)
    xrun hk
    · rename_i hc
      rw [hb1] at hc
      cases f with
      | arr vs =>
        xcut (.value (j + 1 + kk) (.arr (vs ++ [v]) :: fs) bs)
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, hbp, ?_, hno2, hinv, hBl, hbs, hdc, hrL, hrB, hwB,
            hstk⟩, htk, comma_arr_mt ha hj hjl hcj' hk2⟩
          show s'.regs.rdx.toBitVec = _
          rw [hdx', addr_add_mt]
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
          rw [lend_split_mt x.p x.L (j := j + 1) (by lia)]
          xsep hm
        · lia
      | obj kvs k' =>
        have hne : (125#8 : BitVec 8) ≠ 93#8 := by decide
        exact absurd hc hne
    · rename_i hc
      rw [hb1] at hc
      cases f with
      | arr vs =>
        have : (93#8 == 93#8) = true := by decide
        exact absurd (this.symm.trans hc) (by decide)
      | obj kvs k' =>
        xcut (.member (j + 1 + kk) (kvs ++ [(k', v)]) fs bs)
        · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, hbp, ?_, hno2, hinv, hBl, hbs, hdc, hrL, hrB, hwB,
            hstk⟩, htk', comma_obj_mt ha hj hjl hcj' hk2⟩
          show s'.regs.rdx.toBitVec = _
          rw [hdx', addr_add_mt]
        · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
          rw [lend_split_mt x.p x.L (j := j + 1) (by lia)]
          xsep hm
        · lia

theorem r_member_mt {k : Nat} (hk : XInfixAt metaCode k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hsk : skC.Meets 0 (Kraken.Labels.label! "pg_skip_str"))
    (x : MArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (kvs : List (String × Json))
    (fs : List Frame_mt) (bs : List (BitVec 8)) :
    (cuts_mt x R ra t).Region (metaC.Outcome 48 x R ra t) (.member i kvs fs bs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h13, h14, h15, hdf, hkept, h12, hbp, hbx, hno, hinv, hBl, hbs, hdc, hrL, hrB, hwB, hstk⟩,
    htk, hmi⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨eL, heL, hlenL⟩, hL64⟩ := hinv'
  have hie : i ≤ eL := cur_le_mt heL hno
  obtain ⟨hsr, hsw⟩ := stk_acc_mt hsp hstk
  simp only [CutMem_mt] at hmem ⊢
  have hrd0 : RdOK s.regs.rbx.toBitVec 1 := by
    rw [hbx]; exact hrL.sub i 1 (by lia)
  xrun hk
  refine wpS_rd_mt (a := x.p) (L := x.L) i .W8 (addr := s.regs.rbx.toBitVec) (by xent)
    (by simp only [Width.bytes]; lia) hbx (fun r0 => ?_)
  xrun hk
  · xend
    exact meta_give_mt h14 h15 hdf hkept (by have h1 := give_mem_mt hm; xdrop_mt h1)
  · rename_i hb
    have hil : i < x.L.length := by lia
    have hb' : x.L[i] = 0x22#8 := by rw [byte_at_mt hil] at hb; exact hb
    have hno1 : 0x0A#8 ∉ x.L.take (i + 1) := nolf_succ_mt hno hil (by rw [hb']; decide)
    rw [lend_split_mt x.p x.L (j := i + 1) (by lia)]
    xcallHe hsk with (⟨x.p + BitVec.ofNat 64 (i + 1), x.L.drop (i + 1)⟩ : LineArgs) (frame := F1)
    case hd => lia
    case hmem =>
      simp only [skC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, lineInv_drop_mt hinv hno1⟩
      show s.regs.rbx.toBitVec + 1#64 = _
      rw [hbx, addr_one_mt]
    case hacc => exact rd_drop_mt hrL (by lia)
    case hstk => exact stk_call_mt hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (meta_end_mt h14 h15 hkept hends (by xdrop_mt hm')))
    case hret =>
      intro s1 hres
      obtain ⟨n, str, hdx1, hn1, hnoS, hs1⟩ := hres
      have hdx1' : s1.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (i + 1) + BitVec.ofNat 64 n := hdx1
      have hn1' : n ≤ x.L.length - (i + 1) := by have := hn1; simp only [List.length_drop] at this; exact this
      have hnoS' : 0x0A#8 ∉ (x.L.drop (i + 1)).take n := hnoS
      have hs1' : Json.parseStringRest (line (x.L.drop (i + 1))) = some (str, (line (x.L.drop (i + 1))).drop n) :=
        hs1
      have hno2 : 0x0A#8 ∉ x.L.take (i + 1 + n) := nolf_add_mt hno1 hnoS'
      have hie2 : i + 1 + n ≤ eL := cur_le_mt heL hno2
      simp only [skC]
      xrun hk
      rw [mc_split_mt x.p x.L (j := i + 1) (k := i + 1 + n) (by lia) (by lia)]
      xcallHe hws with (⟨x.p + BitVec.ofNat 64 (i + 1 + n), x.L.drop (i + 1 + n)⟩ : LineArgs) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
          emp_sepConj]
        xent
      case hal => exact hal
      case hdf => first | exact hdf | rfl
      case hargs =>
        refine ⟨?_, lineInv_drop_mt hinv hno2⟩
        show s1.regs.rdx.toBitVec = _
        rw [hdx1', addr_add_mt]
      case hacc => exact rd_drop_mt hrL (by lia)
      case hstk => exact stk_call_mt hsp hstk
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s2 hres2
        obtain ⟨kk1, hkk1, hdx2, -, hnoK1, hsk2⟩ := hres2
        have hdx2' : s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (i + 1 + n) + BitVec.ofNat 64 kk1 := hdx2
        have hkk1' : kk1 < x.L.length - (i + 1 + n) := by
          have := hkk1; simp only [List.length_drop] at this; exact this
        have hj1l : i + 1 + n + kk1 < x.L.length := by lia
        have hj1 : Json.skipWs (line (x.L.drop (i + 1 + n))) = line (x.L.drop (i + 1 + n + kk1)) :=
          hsk2.symm.trans (lineAt_drop_mt (by lia) hnoK1)
        have hno3 : 0x0A#8 ∉ x.L.take (i + 1 + n + kk1) := nolf_add_mt hno2 hnoK1
        have hrd1 : RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hdx2', addr_add_mt]; exact hrL.sub (i + 1 + n + kk1) 1 (by lia)
        simp only [SkipWs.skipWsC]
        xnorm
        refine wpS_rd_mt (a := x.p + BitVec.ofNat 64 (i + 1 + n)) (L := x.L.drop (i + 1 + n)) kk1 .W8
          (addr := s2.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; lia) hdx2'
          (fun r1 => ?_)
        xrun hk
        · xend
          exact meta_give_mt h14 h15 (by first | rfl | exact hdf) hkept
            (by have h1 := give_mem_mt hm; xdrop_mt h1)
        · rename_i hc
          rw [byte_drop_mt hj1l] at hc
          have hno4 : 0x0A#8 ∉ x.L.take (i + 1 + n + kk1 + 1) := nolf_succ_mt hno3 hj1l (by rw [hc]; decide)
          have hie4 : i + 1 + n + kk1 + 1 ≤ eL := cur_le_mt heL hno4
          rw [mc_split_mt x.p x.L (j := i + 1 + n) (k := i + 1 + n + kk1 + 1) (by lia) (by lia)]
          xcallHe hws with (⟨x.p + BitVec.ofNat 64 (i + 1 + n + kk1 + 1), x.L.drop (i + 1 + n + kk1 + 1)⟩ : LineArgs)
            (frame := F3)
          case hd => lia
          case hmem =>
            simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
              emp_sepConj]
            xent
          case hal => exact hal
          case hdf => first | rfl | exact hdf
          case hargs =>
            refine ⟨?_, lineInv_drop_mt hinv hno4⟩
            show s2.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (i + 1 + n + kk1 + 1)
            rw [hdx2', addr_add_mt, addr_add_mt, ← Nat.add_assoc]
          case hacc => exact rd_drop_mt hrL (by lia)
          case hstk => exact stk_call_mt hsp hstk
          case hend => intro _ _ _ h; exact h.elim
          case hret =>
            intro s3 hres3
            obtain ⟨kk2, hkk2, hdx3, -, hnoK2, hsk3⟩ := hres3
            have hdx3' : s3.regs.rdx.toBitVec =
                x.p + BitVec.ofNat 64 (i + 1 + n + kk1 + 1) + BitVec.ofNat 64 kk2 := hdx3
            have hkk2' : kk2 < x.L.length - (i + 1 + n + kk1 + 1) := by
              have := hkk2; simp only [List.length_drop] at this; exact this
            have hj2 : Json.skipWs (line (x.L.drop (i + 1 + n + kk1 + 1))) =
                line (x.L.drop (i + 1 + n + kk1 + 1 + kk2)) :=
              hsk3.symm.trans (lineAt_drop_mt (by lia) hnoK2)
            have hno5 : 0x0A#8 ∉ x.L.take (i + 1 + n + kk1 + 1 + kk2) := nolf_add_mt hno4 hnoK2
            simp only [SkipWs.skipWsC]
            xrun hk
            xcut (.value (i + 1 + n + kk1 + 1 + kk2) (.obj kvs str :: fs) bs)
            · refine ⟨⟨hsp, hal, h13, h14, h15, rfl, hkept, h12, hbp, ?_, hno5, hinv, hBl, hbs, hdc, hrL, hrB, hwB,
                hstk⟩, ?_, minv_member_mt hmi hil hb' (by lia) hnoS' hs1' hj1 hj1l hc hj2⟩
              · show s3.regs.rdx.toBitVec = _
                rw [hdx3', addr_add_mt]
              · show bs.take (fs.length + 1) = stk_mt (.obj kvs str :: fs)
                rw [htk, stk_cons_mt]; rfl
            · simp only [CutMem_mt, memRegion_zero, emp_sepConj]
              rw [lend_split_mt x.p x.L (j := i + 1) (by lia),
                mc_split_mt x.p x.L (j := i + 1) (k := i + 1 + n) (by lia) (by lia),
                mc_split_mt x.p x.L (j := i + 1 + n) (k := i + 1 + n + kk1 + 1) (by lia) (by lia)]
              xsep hm
            · lia

end ConLecheX86.Prove.F1.PgMeta

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1

namespace ConLecheX86.Prove.F1.PgMeta
open ConLeche (Json)
variable [XHost]

/-- **`pg_meta` meets its contract `metaC` at level 48**, given the contracts of the two functions it calls
(`ps_skip_ws`, `pg_skip_str`). The entry is written `Kraken.Labels.label! "pg_meta"` (the contract's entry is an
address; the bare string of the task's statement does not type-check). -/
theorem pgMeta_meets_code {k : Nat} (hk : XInfixAt metaCode k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hsk : skC.Meets 0 (Kraken.Labels.label! "pg_skip_str")) :
    metaC.Meets 48 (Kraken.Labels.label! "pg_meta") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts_mt x R ra t).runs_label
    (fun
      | .entry => r_entry_mt hk x R ra t
      | .value i fs bs => r_value_mt hk x R ra t i fs bs
      | .digits s0 c0 c fs bs => r_digits_mt hk x R ra t s0 c0 c fs bs
      | .str i fs bs => r_str_mt hk hsk x R ra t i fs bs
      | .arr i fs bs => r_arr_mt hk hws x R ra t i fs bs
      | .obj i fs bs => r_obj_mt hk hws x R ra t i fs bs
      | .member i kvs fs bs => r_member_mt hk hws hsk x R ra t i kvs fs bs
      | .after e fs v bs => r_after_mt hk hws x R ra t e fs v bs
      | .comma e j f fs v bs => r_comma_mt hk hws x R ra t e j f fs v bs)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F1.PgMeta
