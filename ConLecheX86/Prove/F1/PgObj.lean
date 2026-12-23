import ConLecheX86.Prove.F1.PgKeys
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.NatList

open Kraken.X64

open ConLeche ConLeche.Frontend
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

namespace ConLecheX86.Prove.F1.PgLine

open ConLecheX86.Prove.F1.PgView

set_option maxRecDepth 8192

theorem wd_set_ne_po {lr : List (BitVec 64)} {i w : Nat} {a : BitVec 64} (h : i ≠ w) :
    wd (lr.set i a) w = wd lr w := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem wd_set_eq_po {lr : List (BitVec 64)} {i : Nat} {a : BitVec 64} (h : i < lr.length) :
    wd (lr.set i a) i = a := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem wn_ofNat_po {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The LREC words a row of value kind `vk` at word `o` reads (`rowWords k j` is `rw_po (drowVk k j) (drowW k j)`). -/
def rw_po (vk o : Nat) : List Nat :=
  if vk = 3 ∨ vk = 4 then [o, o + 1] else if vk = 6 then [7, 8] else if vk = 7 then [] else [o]

theorem rowWords_eq_po (k j : Nat) : rowWords k j = rw_po (drowVk k j) (drowW k j) := rfl

theorem rowAt_keep_po {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg} {lr lr' : List (BitVec 64)}
    {fresh fresh' : Bool} {vk o : Nat} {rv : RV} (h : RowAt base L wi lr fresh vk o rv)
    (hw : ∀ w ∈ rw_po vk o, wd lr' w = wd lr w)
    (hn : ∀ p c xs, NatsAt wi p c xs → NatsAt wi' p c xs)
    (hs : vk = 4 → fresh' = true → fresh = true ∧ ∀ p s, StrAt base L wi p s → StrAt base L wi' p s) :
    RowAt base L wi' lr' fresh' vk o rv := by
  rcases (show vk = 1 ∨ vk = 2 ∨ vk = 3 ∨ vk = 4 ∨ vk = 5 ∨ vk = 6 ∨
      (vk ≠ 1 ∧ vk ≠ 2 ∧ vk ≠ 3 ∧ vk ≠ 4 ∧ vk ≠ 5 ∧ vk ≠ 6) by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [RowAt, ↓reduceIte] at h ⊢
    obtain ⟨n, e1, e2⟩ := h
    have e := hw o (by simp [rw_po])
    exact ⟨n, e1, by simp only [wn, e]; exact e2⟩
  · simp only [RowAt, ↓reduceIte] at h ⊢
    obtain ⟨n, e1, e2⟩ := h
    have e := hw o (by simp [rw_po])
    exact ⟨n, e1, by simp only [wn, e]; exact e2⟩
  · simp only [RowAt, ↓reduceIte] at h ⊢
    obtain ⟨xs, e1, e2⟩ := h
    have e := hw o (by simp [rw_po])
    have e' := hw (o + 1) (by simp [rw_po])
    exact ⟨xs, e1, by simp only [wn, e, e']; exact hn _ _ _ e2⟩
  · simp only [RowAt, ↓reduceIte] at h ⊢
    obtain ⟨s, e1, e2, e3⟩ := h
    have e := hw o (by simp [rw_po])
    have e' := hw (o + 1) (by simp [rw_po])
    refine ⟨s, e1, by simp only [wn, e']; exact e2, fun hf => ?_⟩
    obtain ⟨hf0, ht⟩ := hs rfl hf
    rw [e]; exact ht _ _ (e3 hf0)
  · simp only [RowAt, ↓reduceIte] at h ⊢
    obtain ⟨n, e1, e2⟩ := h
    have e := hw o (by simp [rw_po])
    exact ⟨n, e1, by simp only [wn, e]; exact e2⟩
  · simp only [RowAt, ↓reduceIte] at h ⊢
    obtain ⟨n, e1, e2, e3⟩ := h
    have e := hw 7 (by simp [rw_po])
    have e' := hw 8 (by simp [rw_po])
    exact ⟨n, e1, by simp only [wn, e]; exact e2, by simp only [wn, e']; exact e3⟩
  · simp only [RowAt, h1, h2, h3, h4, h5, h6, ↓reduceIte]

theorem rowZero_keep_po {lr lr' : List (BitVec 64)} {vk o : Nat} (h : RowZero lr vk o)
    (hw : ∀ w ∈ rw_po vk o, wd lr' w = wd lr w) : RowZero lr' vk o := by
  rcases (show (vk = 3 ∨ vk = 4) ∨ vk = 6 ∨ vk = 7 ∨ (¬ (vk = 3 ∨ vk = 4) ∧ vk ≠ 6 ∧ vk ≠ 7) by omega) with
    h1 | rfl | rfl | ⟨h1, h2, h3⟩
  · simp only [RowZero, h1, ↓reduceIte] at h ⊢
    exact ⟨(hw o (by simp [rw_po, h1])).trans h.1, (hw (o + 1) (by simp [rw_po, h1])).trans h.2⟩
  · simp only [RowZero, ↓reduceIte] at h ⊢
    exact ⟨(hw 7 (by simp [rw_po])).trans h.1, (hw 8 (by simp [rw_po])).trans h.2⟩
  · simp [RowZero]
  · simp only [RowZero, h1, h2, h3, ↓reduceIte] at h ⊢
    exact (hw o (by simp only [rw_po, h1, h2, h3, ↓reduceIte, List.mem_singleton])).trans h

/-! ## D. Frames -/

/-- `StrAt` reads STRBUF's base and bytes only. -/
theorem strAt_congr_po {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg} {p : BitVec 64} {s : String}
    (h : StrAt base L wi p s) (hb : wi'.sbase = wi.sbase) (hs : wi'.sbuf = wi.sbuf) : StrAt base L wi' p s := by
  unfold StrAt at h ⊢
  rw [hb, hs]; exact h

/-- `NatsAt` is kept when LISTBUF keeps its words below its old top (`pi_natlist`: words put from the top on;
the code's reset of the top after a dropped list; every other callee: LISTBUF unchanged). -/
theorem natsAt_keep_po {wi wi' : LImg} {p : BitVec 64} {c : Nat} {xs : List Nat} (h : NatsAt wi p c xs)
    (hk : Obj.Area.Keep wi.c.LA wi'.c.LA (fun _ => False)) : NatsAt wi' p c xs := by
  obtain ⟨hc, hv, o, hp, hle, hw⟩ := h
  obtain ⟨hb, hl, hn, hkw⟩ := hk
  refine ⟨hc, hv, o, by rw [hb]; exact hp, by omega, ?_⟩
  rw [← hw]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop] at h1 h2
    have e := hkw (o + i) (by omega) (fun h => h)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at e
    exact e

/-- `NatsAt` reads LISTBUF only. -/
theorem natsAt_congr_po {wi wi' : LImg} {p : BitVec 64} {c : Nat} {xs : List Nat} (h : NatsAt wi p c xs)
    (hk : wi'.c.LA = wi.c.LA) : NatsAt wi' p c xs := by
  unfold NatsAt at h ⊢
  rw [hk]; exact h

/-- `pi_natlist`'s words from LISTBUF's top on keep the words below the top. -/
theorem keep_put_po (A : Obj.Area) (xs : List Nat) (n' : Nat) (hn : A.n ≤ n')
    (hl : A.n + xs.length ≤ A.W.length) :
    Obj.Area.Keep A ⟨A.b, NatList.put A.W A.n xs, n'⟩ (fun _ => False) := by
  refine ⟨rfl, NatList.put_length hl, hn, fun j hj _ => ?_⟩
  dsimp only
  rw [NatList.put_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]

/-- The NATs `pi_natlist` put at LISTBUF's top stand there (`NatsAt`), the top raised past them. -/
theorem natsAt_put_po {wi : LImg} {xs : List Nat} (hl : wi.c.LA.n + xs.length ≤ wi.c.LA.W.length)
    (hv : ∀ v ∈ xs, v < 2 ^ 64) {wi' : LImg}
    (hla : wi'.c.LA = ⟨wi.c.LA.b, NatList.put wi.c.LA.W wi.c.LA.n xs, wi.c.LA.n + xs.length⟩) :
    NatsAt wi' (wi.c.LA.b + BitVec.ofNat 64 (8 * wi.c.LA.n)) xs.length xs := by
  refine ⟨rfl, hv, wi.c.LA.n, by rw [hla], by rw [hla]; exact Nat.le_refl _, ?_⟩
  rw [hla]
  dsimp only
  rw [NatList.put_eq, List.append_assoc, List.drop_append_of_le_length (by simp; omega),
    List.drop_take_self, List.nil_append, List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

/-! ## Table facts (decided on the words) -/

theorem str_one_l_po : ∀ k ∈ objKindsL, ∀ j ∈ List.range (nrows k), ∀ j' ∈ List.range (nrows k),
    drowVk k j = 4 → drowVk k j' = 4 → j = j' := by
  decide +kernel

theorem nohints_l_po : ∀ k ∈ objKindsL, k ≠ 18 → ∀ j ∈ List.range (nrows k), drowVk k j ≠ 6 := by
  decide +kernel

theorem hints18_l_po : ∀ j ∈ List.range (nrows 18), drowVk 18 j = 6 → j = 1 := by
  decide +kernel

/-- A kind has at most one STRING row. -/
theorem str_one_po {k j j' : Nat} (hk : IsObjKind k) (hj : j < nrows k) (hj' : j' < nrows k)
    (hv : drowVk k j = 4) (hv' : drowVk k j' = 4) : j = j' :=
  str_one_l_po k (objKind_mem_pk hk) j (List.mem_range.mpr hj) j' (List.mem_range.mpr hj') hv hv'

/-! ## OEnc's rows -/

/-- A seen row's value stands in LREC. -/
theorem oenc_seen_po {k : Nat} {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {st : (okind k).σ} {seen : Nat} {fresh : Bool} (h : OEnc k base L wi lr st seen fresh) {j : Nat}
    (hj : j < nrows k) (hs : seen.testBit j = true) :
    RowAt base L wi lr fresh (drowVk k j) (drowW k j) ((okind k).get st j) :=
  (h.1 j hj).1 hs

/-- A row not seen: its LREC words are zero and its value initial. -/
theorem oenc_unseen_po {k : Nat} {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {st : (okind k).σ} {seen : Nat} {fresh : Bool} (h : OEnc k base L wi lr st seen fresh) {j : Nat}
    (hj : j < nrows k) (hs : seen.testBit j = false) :
    RowZero lr (drowVk k j) (drowW k j) ∧ (okind k).get st j = (okind k).get (okind k).init j :=
  (h.1 j hj).2 hs

theorem rowW_lt_po {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) :
    ∀ w ∈ rw_po (drowVk k j) (drowW k j), 2 ≤ w ∧ w < 12 :=
  (desc_row_pk hk hj).2.2.2.2.1

/-! ## A. The object's start -/

/-! ## B. One row more -/

theorem oenc_step_po {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) {base : BitVec 64}
    {L : List (BitVec 8)} {wi wi' : LImg} {lr lr' : List (BitVec 64)} {st : (okind k).σ} {seen : Nat}
    {fresh fresh' : Bool} {okvs : List (String × Json)} {v : Json} {rv : RV}
    (henc : OEnc k base L wi lr st seen fresh)
    (hdm : decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows k) (hns : seen.testBit j = false)
    (hrv : rvOf (drowVk k j) v = some rv)
    (hrow : RowAt base L wi' lr' fresh' (drowVk k j) (drowW k j) rv)
    (hlr : ∀ w, w ∉ rowWords k j → wd lr' w = wd lr w)
    (hnats : ∀ p c xs, NatsAt wi p c xs → NatsAt wi' p c xs)
    (hstr : fresh' = true → fresh = true ∧ ∀ j' < nrows k, j' ≠ j → seen.testBit j' = true →
      drowVk k j' = 4 → ∀ p s, StrAt base L wi p s → StrAt base L wi' p s)
    (hfr : fresh' = false → fresh = false ∨ drowVk k j = 6) :
    ∃ st', OEnc k base L wi' lr' st' (seen ||| 2 ^ j) fresh' ∧
      decodeMembers (okind k).fields (okvs ++ [(descSpell k j, v)]) 0 (okind k).init =
        .ok (UInt32.ofNat (seen ||| 2 ^ j), st') ∧
      (okind k).get st' j = rv ∧ (∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') ∧
      seen ||| 2 ^ j < 2 ^ nrows k := by
  obtain ⟨-, -, -, -, -, f, hf, hmask, hfok⟩ := desc_row_pk hk hj
  obtain ⟨-, -, h7, -, -⟩ := desc_hdr_pk hk
  obtain ⟨st', hread, hget, hsame⟩ := hfok v st rv hrv
  have hor : seen ||| 2 ^ j < 2 ^ nrows k := Nat.or_lt_two_pow hlt (Nat.pow_lt_pow_right (by omega) hj)
  have hs32 : seen < 2 ^ 32 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
  have hor32 : seen ||| 2 ^ j < 2 ^ 32 := Nat.lt_of_lt_of_le hor (Nat.pow_le_pow_right (by omega) (by omega))
  have hand : seen &&& 2 ^ j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : j = i
    · subst hi; rw [hns]; rfl
    · simp [hi]
  have hdm' := dm_step_pj hdm hf (by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, hmask, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs32, hand]; rfl) hread
  rw [show UInt32.ofNat seen ||| f.mask = UInt32.ofNat (seen ||| 2 ^ j) from by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_or, hmask, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs32,
        Nat.mod_eq_of_lt hor32]] at hdm'
  refine ⟨st', ⟨fun j' hj' => ?_, fun hf' => ?_⟩, hdm', hget, hsame, hor⟩
  · rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases he : j = j'
    · subst he
      simp only [decide_true, Bool.or_true]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [hget]; exact hrow
    · simp only [he, decide_false, Bool.or_false]
      have hdisj : ∀ w ∈ rw_po (drowVk k j') (drowW k j'), wd lr' w = wd lr w := fun w hw =>
        hlr w (desc_disj_pk hk hj' hj (Ne.symm he) w hw)
      rw [hsame j' hj' (Ne.symm he)]
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · exact rowAt_keep_po ((henc.1 j' hj').1 hb) hdisj hnats (fun h4 hf' =>
          ⟨(hstr hf').1, (hstr hf').2 j' hj' (Ne.symm he) hb h4⟩)
      · obtain ⟨hz, hi⟩ := (henc.1 j' hj').2 hb
        exact ⟨rowZero_keep_po hz hdisj, hi⟩
  · rcases hfr hf' with h0 | h6
    · obtain ⟨j'', hj'', hb, hv⟩ := henc.2 h0
      exact ⟨j'', hj'', by rw [Nat.testBit_or, hb]; rfl, hv⟩
    · exact ⟨j, hj, by rw [Nat.testBit_or, Nat.testBit_two_pow]; simp, h6⟩

/-- **A NAT / BOOL / BINFO row stored** (`pg_line__ostore`: `movq %rax, (%rsi,%rcx)`, the row's word `w` at
LREC word `drowW k j`), the other cells as before (`wi'` agrees with `wi` on STRBUF and the reader's cells). -/
theorem oenc_word_po {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) {base : BitVec 64}
    {L : List (BitVec 8)} {wi wi' : LImg} {lr : List (BitVec 64)} {st : (okind k).σ} {seen : Nat}
    {fresh : Bool} {okvs : List (String × Json)} {v : Json} {rv : RV} {w : BitVec 64}
    (henc : OEnc k base L wi lr st seen fresh)
    (hdm : decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows k) (hns : seen.testBit j = false) (hlen : lr.length = 12)
    (hvk : drowVk k j = 1 ∨ drowVk k j = 2 ∨ drowVk k j = 5) (hrv : rvOf (drowVk k j) v = some rv)
    (hwn : ∀ n, rv = .nat n → n < 2 ^ 64 ∧ w = BitVec.ofNat 64 n)
    (hwb : ∀ b, rv = .bool b → w = BitVec.ofNat 64 b.toNat)
    (hwi : ∀ b, rv = .binfo b → w = BitVec.ofNat 64 (biCode b))
    (hb : wi'.sbase = wi.sbase) (hsb : wi'.sbuf = wi.sbuf) (hc : wi'.c = wi.c) :
    ∃ st', OEnc k base L wi' (lr.set (drowW k j) w) st' (seen ||| 2 ^ j) fresh ∧
      decodeMembers (okind k).fields (okvs ++ [(descSpell k j, v)]) 0 (okind k).init =
        .ok (UInt32.ofNat (seen ||| 2 ^ j), st') ∧
      (okind k).get st' j = rv ∧ (∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') ∧
      seen ||| 2 ^ j < 2 ^ nrows k := by
  have hrw : rowWords k j = [drowW k j] := by rcases hvk with h | h | h <;> simp [rowWords, h]
  have ho : drowW k j < 12 := (rowW_lt_po hk hj (drowW k j) (by rw [← rowWords_eq_po, hrw]; simp)).2
  have e : wd (lr.set (drowW k j) w) (drowW k j) = w := wd_set_eq_po (by omega)
  refine oenc_step_po hk hj henc hdm hlt hns hrv ?_ ?_ (fun _ _ _ h => natsAt_congr_po h (by rw [hc]))
    (fun hf => ⟨hf, fun _ _ _ _ _ _ _ h => strAt_congr_po h hb hsb⟩) (fun hf => Or.inl hf)
  · rcases hvk with h | h | h <;> rw [h] at hrv ⊢ <;> simp only [rvOf, ↓reduceIte] at hrv <;>
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hrv <;> simp only [RowAt, ↓reduceIte]
    · obtain ⟨hlt', hw'⟩ := hwn a rfl
      exact ⟨a, rfl, by simp only [wn]; rw [e, hw', wn_ofNat_po hlt']⟩
    · exact ⟨a, rfl, by simp only [wn]; rw [e, hwb a rfl]; exact wn_ofNat_po (by cases a <;> decide)⟩
    · exact ⟨a, rfl, by simp only [wn]; rw [e, hwi a rfl]; exact wn_ofNat_po (by cases a <;> decide)⟩
  · intro w' hw'
    apply wd_set_ne_po
    intro he; apply hw'; rw [← he, hrw]; simp

/-- **A NATLIST row** (`pg_line__olist`: `pi_natlist` with the row's LREC slot: the list's pointer and count at
LREC words `drowW k j`, `+ 1`; LISTBUF keeps its words below its old top). -/
theorem oenc_list_po {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) {base : BitVec 64}
    {L : List (BitVec 8)} {wi wi' : LImg} {lr : List (BitVec 64)} {st : (okind k).σ} {seen : Nat}
    {fresh : Bool} {okvs : List (String × Json)} {v : Json} {xs : List Nat} {ptr : BitVec 64}
    (henc : OEnc k base L wi lr st seen fresh)
    (hdm : decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows k) (hns : seen.testBit j = false) (hlen : lr.length = 12)
    (hvk : drowVk k j = 3) (hrv : v.natList? = some xs) (hxl : xs.length < 2 ^ 64)
    (hna : NatsAt wi' ptr xs.length xs) (hla : Obj.Area.Keep wi.c.LA wi'.c.LA (fun _ => False))
    (hb : wi'.sbase = wi.sbase) (hsb : wi'.sbuf = wi.sbuf) :
    ∃ st', OEnc k base L wi' ((lr.set (drowW k j) ptr).set (drowW k j + 1) (BitVec.ofNat 64 xs.length)) st'
        (seen ||| 2 ^ j) fresh ∧
      decodeMembers (okind k).fields (okvs ++ [(descSpell k j, v)]) 0 (okind k).init =
        .ok (UInt32.ofNat (seen ||| 2 ^ j), st') ∧
      (okind k).get st' j = .nats xs ∧ (∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') ∧
      seen ||| 2 ^ j < 2 ^ nrows k := by
  have hrw : rowWords k j = [drowW k j, drowW k j + 1] := by simp [rowWords, hvk]
  have ho : drowW k j + 1 < 12 :=
    (rowW_lt_po hk hj (drowW k j + 1) (by rw [← rowWords_eq_po, hrw]; simp)).2
  have e1 : wd ((lr.set (drowW k j) ptr).set (drowW k j + 1) (BitVec.ofNat 64 xs.length)) (drowW k j) = ptr := by
    rw [wd_set_ne_po (by omega), wd_set_eq_po (by omega)]
  have e2 : wd ((lr.set (drowW k j) ptr).set (drowW k j + 1) (BitVec.ofNat 64 xs.length)) (drowW k j + 1) =
      BitVec.ofNat 64 xs.length := wd_set_eq_po (by simp; omega)
  refine oenc_step_po hk hj henc hdm hlt hns (rv := .nats xs) (by rw [hvk]; simp [rvOf, hrv]) ?_ ?_
    (fun _ _ _ h => natsAt_keep_po h hla)
    (fun hf => ⟨hf, fun _ _ _ _ _ _ _ h => strAt_congr_po h hb hsb⟩) (fun hf => Or.inl hf)
  · rw [hvk]; simp only [RowAt, ↓reduceIte]
    exact ⟨xs, rfl, by simp only [wn, e1, e2, wn_ofNat_po hxl]; exact hna⟩
  · intro w' hw'
    rw [hrw] at hw'
    simp only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, or_false] at hw'
    rw [wd_set_ne_po (Ne.symm hw'.2), wd_set_ne_po (Ne.symm hw'.1)]

/-- **A STRING row** (`pg_line__ostr`: `ps_str` with the row's LREC slot: the string's pointer and length at LREC
words `drowW k j`, `+ 1`; STRBUF may change: the kind's only STRING row is this one). While `fresh`, the
string's bytes are where `StrAt` says in the new cells. -/
theorem oenc_str_po {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) {base : BitVec 64}
    {L : List (BitVec 8)} {wi wi' : LImg} {lr : List (BitVec 64)} {st : (okind k).σ} {seen : Nat}
    {fresh : Bool} {okvs : List (String × Json)} {s : String} {ptr : BitVec 64}
    (henc : OEnc k base L wi lr st seen fresh)
    (hdm : decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows k) (hns : seen.testBit j = false) (hlen : lr.length = 12)
    (hvk : drowVk k j = 4) (hsl : s.utf8ByteSize < 2 ^ 64) (hsa : fresh = true → StrAt base L wi' ptr s)
    (hc : wi'.c = wi.c) :
    ∃ st', OEnc k base L wi' ((lr.set (drowW k j) ptr).set (drowW k j + 1) (BitVec.ofNat 64 s.utf8ByteSize)) st'
        (seen ||| 2 ^ j) fresh ∧
      decodeMembers (okind k).fields (okvs ++ [(descSpell k j, .str s)]) 0 (okind k).init =
        .ok (UInt32.ofNat (seen ||| 2 ^ j), st') ∧
      (okind k).get st' j = .str s ∧ (∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') ∧
      seen ||| 2 ^ j < 2 ^ nrows k := by
  have hrw : rowWords k j = [drowW k j, drowW k j + 1] := by simp [rowWords, hvk]
  have ho : drowW k j + 1 < 12 :=
    (rowW_lt_po hk hj (drowW k j + 1) (by rw [← rowWords_eq_po, hrw]; simp)).2
  have e1 : wd ((lr.set (drowW k j) ptr).set (drowW k j + 1) (BitVec.ofNat 64 s.utf8ByteSize)) (drowW k j) =
      ptr := by
    rw [wd_set_ne_po (by omega), wd_set_eq_po (by omega)]
  have e2 : wd ((lr.set (drowW k j) ptr).set (drowW k j + 1) (BitVec.ofNat 64 s.utf8ByteSize)) (drowW k j + 1) =
      BitVec.ofNat 64 s.utf8ByteSize := wd_set_eq_po (by simp; omega)
  refine oenc_step_po hk hj henc hdm hlt hns (rv := .str s) (by rw [hvk]; simp [rvOf, Json.str?]) ?_ ?_
    (fun _ _ _ h => natsAt_congr_po h (by rw [hc]))
    (fun hf => ⟨hf, fun j' hj' hne _ h4 => absurd (str_one_po hk hj' hj h4 hvk) hne⟩) (fun hf => Or.inl hf)
  · rw [hvk]; simp only [RowAt, ↓reduceIte]
    exact ⟨s, rfl, by simp only [wn, e2, wn_ofNat_po hsl], fun hf => by rw [e1]; exact hsa hf⟩
  · intro w' hw'
    rw [hrw] at hw'
    simp only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, or_false] at hw'
    rw [wd_set_ne_po (Ne.symm hw'.2), wd_set_ne_po (Ne.symm hw'.1)]

/-- **A dropped row** (value kind 7, `all`: `pi_natlist` into the frame, LISTBUF's top given back; LREC
unchanged). -/
theorem oenc_drop_po {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) {base : BitVec 64}
    {L : List (BitVec 8)} {wi wi' : LImg} {lr : List (BitVec 64)} {st : (okind k).σ} {seen : Nat}
    {fresh : Bool} {okvs : List (String × Json)} {v : Json} {xs : List Nat}
    (henc : OEnc k base L wi lr st seen fresh)
    (hdm : decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows k) (hns : seen.testBit j = false)
    (hvk : drowVk k j = 7) (hrv : v.natList? = some xs)
    (hla : Obj.Area.Keep wi.c.LA wi'.c.LA (fun _ => False)) (hb : wi'.sbase = wi.sbase)
    (hsb : wi'.sbuf = wi.sbuf) :
    ∃ st', OEnc k base L wi' lr st' (seen ||| 2 ^ j) fresh ∧
      decodeMembers (okind k).fields (okvs ++ [(descSpell k j, v)]) 0 (okind k).init =
        .ok (UInt32.ofNat (seen ||| 2 ^ j), st') ∧
      (okind k).get st' j = .none ∧ (∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') ∧
      seen ||| 2 ^ j < 2 ^ nrows k :=
  oenc_step_po hk hj henc hdm hlt hns (rv := .none) (by rw [hvk]; simp [rvOf, hrv])
    (by rw [hvk]; simp [RowAt]) (fun _ _ => rfl) (fun _ _ _ h => natsAt_keep_po h hla)
    (fun hf => ⟨hf, fun _ _ _ _ _ _ _ h => strAt_congr_po h hb hsb⟩) (fun hf => Or.inl hf)

theorem src_step_po {k j : Nat} {base s24 : BitVec 64} {L : List (BitVec 8)} {st st' : (okind k).σ} {seen : Nat}
    (h : ∀ j' < nrows k, seen.testBit j' = true → drowVk k j' = 4 →
      ∃ sb str rest, s24 = base + BitVec.ofNat 64 sb ∧ (okind k).get st j' = .str str ∧ sb ≤ L.length ∧
        0x0A#8 ∉ L.take sb ∧ parseStringRest (line (L.drop sb)) = some (str, rest))
    (hv : drowVk k j ≠ 4) (hsame : ∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') :
    ∀ j' < nrows k, (seen ||| 2 ^ j).testBit j' = true → drowVk k j' = 4 →
      ∃ sb str rest, s24 = base + BitVec.ofNat 64 sb ∧ (okind k).get st' j' = .str str ∧ sb ≤ L.length ∧
        0x0A#8 ∉ L.take sb ∧ parseStringRest (line (L.drop sb)) = some (str, rest) := by
  intro j' hj' hb h4
  rw [Nat.testBit_or, Nat.testBit_two_pow] at hb
  by_cases he : j = j'
  · subst he; exact absurd h4 hv
  · simp only [he, decide_false, Bool.or_false] at hb
    obtain ⟨sb, str, rest, a, b, c, d, e⟩ := h j' hj' hb h4
    exact ⟨sb, str, rest, a, by rw [hsame j' hj' (Ne.symm he)]; exact b, c, d, e⟩

theorem src_str_po {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) {base s24 : BitVec 64}
    {L : List (BitVec 8)} {st' : (okind k).σ} {seen sb : Nat} {s : String} {rest : List UInt8}
    (hv : drowVk k j = 4) (hs24 : s24 = base + BitVec.ofNat 64 sb) (hget : (okind k).get st' j = .str s)
    (hsb : sb ≤ L.length) (hnl : 0x0A#8 ∉ L.take sb) (hps : parseStringRest (line (L.drop sb)) = some (s, rest)) :
    ∀ j' < nrows k, (seen ||| 2 ^ j).testBit j' = true → drowVk k j' = 4 →
      ∃ sb str rest, s24 = base + BitVec.ofNat 64 sb ∧ (okind k).get st' j' = .str str ∧ sb ≤ L.length ∧
        0x0A#8 ∉ L.take sb ∧ parseStringRest (line (L.drop sb)) = some (str, rest) := by
  intro j' hj' _ h4
  have := str_one_po hk hj' hj h4 hv
  subst this
  exact ⟨sb, s, rest, hs24, hget, hsb, hnl, hps⟩

/-! ## C. The close: helpers -/

theorem ra1_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {fresh : Bool}
    {o n : Nat} (h : RowAt base L wi lr fresh 1 o (.nat n)) : wn lr o = n := by
  simp only [RowAt, ↓reduceIte] at h; obtain ⟨n', h1, h2⟩ := h; cases h1; exact h2

theorem ra2_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {fresh : Bool}
    {o : Nat} {b : Bool} (h : RowAt base L wi lr fresh 2 o (.bool b)) : wn lr o = b.toNat := by
  simp only [RowAt, ↓reduceIte] at h; obtain ⟨n', h1, h2⟩ := h; cases h1; exact h2

theorem ra3_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {fresh : Bool}
    {o : Nat} {xs : List Nat} (h : RowAt base L wi lr fresh 3 o (.nats xs)) :
    NatsAt wi (wd lr o) (wn lr (o + 1)) xs := by
  simp only [RowAt, ↓reduceIte] at h; obtain ⟨n', h1, h2⟩ := h; cases h1; exact h2

theorem ra4_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {fresh : Bool}
    {o : Nat} {s : String} (h : RowAt base L wi lr fresh 4 o (.str s)) :
    wn lr (o + 1) = s.utf8ByteSize ∧ (fresh = true → StrAt base L wi (wd lr o) s) := by
  simp only [RowAt, ↓reduceIte] at h; obtain ⟨n', h1, h2⟩ := h; cases h1; exact h2

theorem ra6_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {fresh : Bool}
    {o : Nat} {hh : HintsRec} (h : RowAt base L wi lr fresh 6 o (.hints hh)) :
    wn lr 7 = hCode hh ∧ wn lr 8 = hHeight hh := by
  simp only [RowAt, ↓reduceIte] at h; obtain ⟨n', h1, h2⟩ := h; cases h1; exact h2

theorem ra5_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {fresh : Bool}
    {o : Nat} {b : BinderInfoRec} (h : RowAt base L wi lr fresh 5 o (.binfo b)) : wn lr o = biCode b := by
  simp only [RowAt, ↓reduceIte] at h; obtain ⟨n', h1, h2⟩ := h; cases h1; exact h2

theorem rz2_po {lr : List (BitVec 64)} {o : Nat} (h : RowZero lr 2 o) : wd lr o = 0#64 := by
  simp only [RowZero, ↓reduceIte, show ¬ ((2 : Nat) = 3 ∨ (2 : Nat) = 4) by decide] at h; exact h

theorem rz6_po {lr : List (BitVec 64)} {o : Nat} (h : RowZero lr 6 o) : wd lr 7 = 0#64 ∧ wd lr 8 = 0#64 := by
  simp only [RowZero, ↓reduceIte, show ¬ ((6 : Nat) = 3 ∨ (6 : Nat) = 4) by decide] at h; exact h

theorem bit_po {seen m j : Nat} (h : seen &&& m = m) (hb : m.testBit j = true) : seen.testBit j = true := by
  have := congrArg (fun x => Nat.testBit x j) h
  simp only [Nat.testBit_and, hb, Bool.and_true] at this
  exact this

theorem fresh_po {k : Nat} (hk : IsObjKind k) (hne : k ≠ 18) {base : BitVec 64} {L : List (BitVec 8)}
    {wi : LImg} {lr : List (BitVec 64)} {st : (okind k).σ} {seen : Nat} {fresh : Bool}
    (h : OEnc k base L wi lr st seen fresh) : fresh = true := by
  cases hf : fresh
  · obtain ⟨j, hj, -, h6⟩ := h.2 hf
    exact absurd h6 (nohints_l_po k (objKind_mem_pk hk) hne j (List.mem_range.mpr hj))
  · rfl

theorem dec_close_po {k : Nat} (hk : IsObjKind k) {st : (okind k).σ} {seen : Nat}
    {okvs : List (String × Json)}
    (hdm : decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows k) (hreq : seen &&& dreq k = dreq k) :
    decodeObject (okind k).fields (okind k).req (okind k).init (okind k).pay (.obj okvs) =
      .ok ((okind k).pay st) := by
  obtain ⟨hr, -, h7, -, -⟩ := desc_hdr_pk hk
  have hs32 : seen < 2 ^ 32 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
  apply dobj_close_pj hdm
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs32, ← hr, hreq]

/-- **The object's close, a kind but `def`** (`pg_line__oend`: `}`, every required bit seen): con-leche's
decoder gives the payload of the final state, and LREC stands for it (`PlAt`). -/
theorem oenc_close_po {k : Nat} (hk : IsObjKind k) (hne : k ≠ 18) {base : BitVec 64} {L : List (BitVec 8)}
    {wi : LImg} {lr : List (BitVec 64)} {st : (okind k).σ} {seen : Nat} {fresh : Bool}
    {okvs : List (String × Json)} (henc : OEnc k base L wi lr st seen fresh)
    (hdm : decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows k) (hreq : seen &&& dreq k = dreq k) (h0 : wn lr 0 = k) :
    decodeObject (okind k).fields (okind k).req (okind k).init (okind k).pay (.obj okvs) = .ok ((okind k).pay st) ∧
      PlAt base L wi lr ((okind k).pay st) := by
  refine ⟨dec_close_po hk hdm hlt hreq, ?_⟩
  have hf := fresh_po hk hne henc
  have R : ∀ j (hj : j < nrows k), (dreq k).testBit j = true →
      RowAt base L wi lr fresh (drowVk k j) (drowW k j) ((okind k).get st j) := fun j hj hb =>
    oenc_seen_po henc hj (bit_po hreq hb)
  rcases objKind_cases_pk hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    obtain ⟨q, s⟩ := st
    have r0 := ra1_po (R 0 (by decide) (by decide))
    have r1 := ra4_po (R 1 (by decide) (by decide))
    show PlAt base L wi lr (.name (.str q s))
    simp only [PlAt]
    exact ⟨h0, r0, r1.1, r1.2 hf⟩
  ·
    obtain ⟨n, q⟩ := st
    have r0 := ra1_po (R 0 (by decide) (by decide))
    have r1 := ra1_po (R 1 (by decide) (by decide))
    show PlAt base L wi lr (.name (.num q n))
    simp only [PlAt]
    exact ⟨h0, r1, r0⟩
  ·
    obtain ⟨n, us⟩ := st
    have r0 := ra1_po (R 0 (by decide) (by decide))
    have r1 := ra3_po (R 1 (by decide) (by decide))
    show PlAt base L wi lr (.expr (.const n us))
    simp only [PlAt]
    exact ⟨h0, r0, r1⟩
  ·
    obtain ⟨a, f⟩ := st
    have r0 := ra1_po (R 0 (by decide) (by decide))
    have r1 := ra1_po (R 1 (by decide) (by decide))
    show PlAt base L wi lr (.expr (.app f a))
    simp only [PlAt]
    exact ⟨h0, r1, r0⟩
  ·
    obtain ⟨bi, b, n, t⟩ := st
    have r0 := ra5_po (R 0 (by decide) (by decide))
    have r1 := ra1_po (R 1 (by decide) (by decide))
    have r2 := ra1_po (R 2 (by decide) (by decide))
    have r3 := ra1_po (R 3 (by decide) (by decide))
    show PlAt base L wi lr (.expr (.lam n bi t b))
    simp only [PlAt]
    exact ⟨h0, r2, r0, r3, r1⟩
  ·
    obtain ⟨bi, b, n, t⟩ := st
    have r0 := ra5_po (R 0 (by decide) (by decide))
    have r1 := ra1_po (R 1 (by decide) (by decide))
    have r2 := ra1_po (R 2 (by decide) (by decide))
    have r3 := ra1_po (R 3 (by decide) (by decide))
    show PlAt base L wi lr (.expr (.forallE n bi t b))
    simp only [PlAt]
    exact ⟨h0, r2, r0, r3, r1⟩
  ·
    obtain ⟨b, n, d, t, v⟩ := st
    have r0 := ra1_po (R 0 (by decide) (by decide))
    have r1 := ra1_po (R 1 (by decide) (by decide))
    have r3 := ra1_po (R 3 (by decide) (by decide))
    have r4 := ra1_po (R 4 (by decide) (by decide))
    have r2 : wn lr 6 = d.toNat := by
      cases hb : seen.testBit 2
      · obtain ⟨hz, hi⟩ := oenc_unseen_po henc (j := 2) (by decide) hb
        have hd : RV.bool d = RV.bool false := hi
        cases hd
        have z : wd lr 6 = 0#64 := rz2_po hz
        show (wd lr 6).toNat = false.toNat
        rw [z]; rfl
      · exact ra2_po (oenc_seen_po henc (j := 2) (by decide) hb)
    show PlAt base L wi lr (.expr (.letE n t v b d))
    simp only [PlAt]
    exact ⟨h0, r1, r3, r4, r0, r2⟩
  ·
    obtain ⟨i, s, t⟩ := st
    have r0 := ra1_po (R 0 (by decide) (by decide))
    have r1 := ra1_po (R 1 (by decide) (by decide))
    have r2 := ra1_po (R 2 (by decide) (by decide))
    show PlAt base L wi lr (.expr (.proj t i s))
    simp only [PlAt]
    exact ⟨h0, r2, r0, r1⟩
  ·
    obtain ⟨⟨nm, lps, ty⟩, uns, val, hin, saf, kd⟩ := st
    have r0 := ra2_po (R 0 (by decide) (by decide))
    have r1 := ra3_po (R 1 (by decide) (by decide))
    have r2 := ra1_po (R 2 (by decide) (by decide))
    have r3 := ra1_po (R 3 (by decide) (by decide))
    show PlAt base L wi lr (.decl (.ax ⟨nm, lps, ty⟩ uns))
    simp only [PlAt, CVAt]
    exact ⟨h0, ⟨r2, r1, r3⟩, r0⟩
  · exact absurd rfl hne
  ·
    obtain ⟨⟨nm, lps, ty⟩, uns, val, hin, saf, kd⟩ := st
    have r1 := ra3_po (R 1 (by decide) (by decide))
    have r2 := ra1_po (R 2 (by decide) (by decide))
    have r3 := ra1_po (R 3 (by decide) (by decide))
    have r4 := ra1_po (R 4 (by decide) (by decide))
    show PlAt base L wi lr (.decl (.thm ⟨nm, lps, ty⟩ val))
    simp only [PlAt, CVAt]
    exact ⟨h0, ⟨r2, r1, r3⟩, r4⟩
  ·
    obtain ⟨⟨nm, lps, ty⟩, uns, val, hin, saf, kd⟩ := st
    have r1 := ra2_po (R 1 (by decide) (by decide))
    have r2 := ra3_po (R 2 (by decide) (by decide))
    have r3 := ra1_po (R 3 (by decide) (by decide))
    have r4 := ra1_po (R 4 (by decide) (by decide))
    have r5 := ra1_po (R 5 (by decide) (by decide))
    show PlAt base L wi lr (.decl (.opaq ⟨nm, lps, ty⟩ val uns))
    simp only [PlAt, CVAt]
    exact ⟨h0, ⟨r3, r2, r4⟩, r5, r1⟩
  ·
    obtain ⟨⟨nm, lps, ty⟩, uns, val, hin, saf, kd⟩ := st
    have r0 := ra4_po (R 0 (by decide) (by decide))
    have r1 := ra3_po (R 1 (by decide) (by decide))
    have r2 := ra1_po (R 2 (by decide) (by decide))
    have r3 := ra1_po (R 3 (by decide) (by decide))
    show PlAt base L wi lr (.decl (.quot ⟨nm, lps, ty⟩ kd))
    simp only [PlAt, CVAt]
    exact ⟨h0, ⟨r2, r1, r3⟩, r0.1, r0.2 hf⟩

/-- **`def`'s close without a `hints` row** (bit 1 of `seen` clear): the code puts the default `regular 0`'s
code 2 at LREC word 7 (word 8 is 0), and LREC stands for the payload. -/
theorem oenc_close_def_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {st : (okind 18).σ} {seen : Nat} {fresh : Bool} {okvs : List (String × Json)}
    (henc : OEnc 18 base L wi lr st seen fresh)
    (hdm : decodeMembers (okind 18).fields okvs 0 (okind 18).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows 18) (hreq : seen &&& dreq 18 = dreq 18) (h0 : wn lr 0 = 18)
    (hlen : lr.length = 12) (hh : seen.testBit 1 = false) :
    decodeObject (okind 18).fields (okind 18).req (okind 18).init (okind 18).pay (.obj okvs) =
        .ok ((okind 18).pay st) ∧
      PlAt base L wi (lr.set 7 2#64) ((okind 18).pay st) := by
  refine ⟨dec_close_po (by unfold IsObjKind; omega) hdm hlt hreq, ?_⟩
  have hf : fresh = true := by
    cases hf : fresh
    · obtain ⟨j, hj, hb, h6⟩ := henc.2 hf
      have := hints18_l_po j (List.mem_range.mpr hj) h6
      subst this; rw [hh] at hb; cases hb
    · rfl
  have R : ∀ j (hj : j < nrows 18), (dreq 18).testBit j = true →
      RowAt base L wi lr fresh (drowVk 18 j) (drowW 18 j) ((okind 18).get st j) := fun j hj hb =>
    oenc_seen_po henc hj (bit_po hreq hb)
  obtain ⟨⟨nm, lps, ty⟩, uns, val, hin, saf, kd⟩ := st
  obtain ⟨hz, hi⟩ := oenc_unseen_po henc (j := 1) (by decide) hh
  have hd : RV.hints hin = RV.hints (.regular 0) := hi
  cases hd
  have z : wd lr 7 = 0#64 ∧ wd lr 8 = 0#64 := rz6_po hz
  have r2 := ra3_po (R 2 (by decide) (by decide))
  have r3 := ra1_po (R 3 (by decide) (by decide))
  have r4 := ra4_po (R 4 (by decide) (by decide))
  have r5 := ra1_po (R 5 (by decide) (by decide))
  have r6 := ra1_po (R 6 (by decide) (by decide))
  have ew : ∀ w, w ≠ 7 → wd (lr.set 7 2#64) w = wd lr w := fun w hw => wd_set_ne_po (Ne.symm hw)
  have e7 : wd (lr.set 7 2#64) 7 = 2#64 := wd_set_eq_po (by omega)
  show PlAt base L wi (lr.set 7 2#64) (.decl (.defn ⟨nm, lps, ty⟩ val (.regular 0) saf))
  simp only [PlAt, CVAt, wn, ew 0 (by decide), ew 2 (by decide), ew 3 (by decide), ew 4 (by decide),
    ew 5 (by decide), ew 6 (by decide), ew 8 (by decide), ew 9 (by decide), ew 10 (by decide), e7, z.2]
  exact ⟨h0, ⟨r3, r2, r5⟩, r6, rfl, rfl, r4.1, r4.2 hf⟩

theorem oenc_close_redo_po {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {st : (okind 18).σ} {seen : Nat} {fresh : Bool} {okvs : List (String × Json)}
    (henc : OEnc 18 base L wi lr st seen fresh)
    (hdm : decodeMembers (okind 18).fields okvs 0 (okind 18).init = .ok (UInt32.ofNat seen, st))
    (hlt : seen < 2 ^ nrows 18) (hreq : seen &&& dreq 18 = dreq 18) (h0 : wn lr 0 = 18)
    (hh : seen.testBit 1 = true) :
    decodeObject (okind 18).fields (okind 18).req (okind 18).init (okind 18).pay (.obj okvs) =
        .ok ((okind 18).pay st) ∧
      4 < nrows 18 ∧ seen.testBit 4 = true ∧ drowVk 18 4 = 4 ∧
      ∃ cv v h str, (okind 18).pay st = .decl (.defn cv v h str) ∧ (okind 18).get st 4 = .str str ∧
        wn lr 0 = 18 ∧ CVAt wi lr cv ∧ wn lr 6 = v ∧ wn lr 7 = hCode h ∧ wn lr 8 = hHeight h := by
  refine ⟨dec_close_po (by unfold IsObjKind; omega) hdm hlt hreq, by decide, bit_po hreq (by decide),
    by decide, ?_⟩
  have R : ∀ j (hj : j < nrows 18), (dreq 18).testBit j = true →
      RowAt base L wi lr fresh (drowVk 18 j) (drowW 18 j) ((okind 18).get st j) := fun j hj hb =>
    oenc_seen_po henc hj (bit_po hreq hb)
  obtain ⟨⟨nm, lps, ty⟩, uns, val, hin, saf, kd⟩ := st
  have r1 := ra6_po (oenc_seen_po henc (j := 1) (by decide) hh)
  have r2 := ra3_po (R 2 (by decide) (by decide))
  have r3 := ra1_po (R 3 (by decide) (by decide))
  have r5 := ra1_po (R 5 (by decide) (by decide))
  have r6 := ra1_po (R 6 (by decide) (by decide))
  exact ⟨⟨nm, lps, ty⟩, val, hin, saf, rfl, rfl, h0, ⟨r3, r2, r5⟩, r6, r1.1, r1.2⟩

/-- **`pg_line__redo`**: the safety string read again by `ps_str` into LREC words 9, 10 (its pointer, its length):
LREC stands for the `defn` payload. -/
theorem redo_po {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg} {lr : List (BitVec 64)} {cv : CVRec}
    {v : Nat} {h : HintsRec} {str : String} {ptr : BitVec 64}
    (h0 : wn lr 0 = 18) (hcv : CVAt wi lr cv) (h6 : wn lr 6 = v) (h7 : wn lr 7 = hCode h)
    (h8 : wn lr 8 = hHeight h) (hlen : lr.length = 12) (hc : wi'.c = wi.c) (hsa : StrAt base L wi' ptr str)
    (hsl : str.utf8ByteSize < 2 ^ 64) :
    PlAt base L wi' ((lr.set 9 ptr).set 10 (BitVec.ofNat 64 str.utf8ByteSize)) (.decl (.defn cv v h str)) := by
  have ew : ∀ w, w ≠ 9 → w ≠ 10 →
      wd ((lr.set 9 ptr).set 10 (BitVec.ofNat 64 str.utf8ByteSize)) w = wd lr w := fun w h1 h2 => by
    rw [wd_set_ne_po (Ne.symm h2), wd_set_ne_po (Ne.symm h1)]
  have e9 : wd ((lr.set 9 ptr).set 10 (BitVec.ofNat 64 str.utf8ByteSize)) 9 = ptr := by
    rw [wd_set_ne_po (by decide), wd_set_eq_po (by omega)]
  have e10 : wd ((lr.set 9 ptr).set 10 (BitVec.ofNat 64 str.utf8ByteSize)) 10 = BitVec.ofNat 64 str.utf8ByteSize :=
    wd_set_eq_po (by simp; omega)
  obtain ⟨a, b, c⟩ := hcv
  simp only [PlAt, CVAt, wn, ew 0 (by decide) (by decide), ew 2 (by decide) (by decide),
    ew 3 (by decide) (by decide), ew 4 (by decide) (by decide), ew 5 (by decide) (by decide),
    ew 6 (by decide) (by decide), ew 7 (by decide) (by decide), ew 8 (by decide) (by decide), e9, e10,
    wn_ofNat_po hsl]
  exact ⟨h0, ⟨a, natsAt_congr_po b (by rw [hc]), c⟩, h6, h7, h8, trivial, hsa⟩

end ConLecheX86.Prove.F1.PgLine
