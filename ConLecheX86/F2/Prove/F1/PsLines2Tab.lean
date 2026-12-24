import ConLecheX86.F2.Prove.F1.PsLines2State

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.F2.Prove.F1.PsLines2

open ConLecheX86.Prove.F1 (bytesU line)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length isDigit_of_mem_digitsN lf_not_mem_digitsN
  parse_hitN)
open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (map_toBitVec_bytesU bytesU_map_toBitVec parse_digitsN)

/-- The multiplier of the hash (the text's `movabsq`). -/
abbrev cMul : BitVec 64 := 11400714819323198485#64

/-- The place at which the text `t` is asked. -/
def slot (k : Nat) (t : BitVec 64) : Nat := (cMul * t).toNat / 2 ^ (64 - k)

theorem slot_lt {k : Nat} (hk : k ≤ 64) (t : BitVec 64) : slot k t < 2 ^ k := by
  unfold slot
  rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by simp)), ← Nat.pow_add, show k + (64 - k) = 64 by omega]
  exact (cMul * t).isLt

theorem slot_zero (k : Nat) : slot k 0#64 = 0 := by simp [slot]

theorem slot_one12 : slot 12 1#64 = 2531 := by decide
theorem slot_one10 : slot 10 1#64 = 632 := by decide

/-- The table's invariant. `vals` has two words a place: the value, then the length. -/
structure Tab (Good : BitVec 64 → BitVec 32 → BitVec 32 → Prop) (k : Nat) (keys : List (BitVec 64))
    (vals : List (BitVec 32)) : Prop where
  lk : keys.length = 2 ^ k
  lv : vals.length = 2 * 2 ^ k
  zero : keys[0]? ≠ some 0#64
  good : ∀ (p : Nat) (t : BitVec 64) (v n : BitVec 32), keys[p]? = some t → t ≠ 0#64 → slot k t = p →
    vals[2 * p]? = some v → vals[2 * p + 1]? = some n → Good t v n

variable {Good Good' : BitVec 64 → BitVec 32 → BitVec 32 → Prop} {k : Nat} {keys : List (BitVec 64)}
  {vals : List (BitVec 32)}

/-- **A text that meets the key at its place.** -/
theorem Tab.look (h : Tab Good k keys vals) {t : BitVec 64} {v n : BitVec 32} (hk : keys[slot k t]? = some t)
    (hv : vals[2 * slot k t]? = some v) (hn : vals[2 * slot k t + 1]? = some n) : Good t v n := by
  refine h.good _ t v n hk ?_ rfl hv hn
  rintro rfl
  rw [slot_zero] at hk
  exact h.zero hk

/-- The table stays when `Good` only gains (more ids are defined, the old ones keep their handles). -/
theorem Tab.mono (h : Tab Good k keys vals) (hg : ∀ t v n, Good t v n → Good' t v n) : Tab Good' k keys vals :=
  ⟨h.lk, h.lv, h.zero, fun p t v n h1 h2 h3 h4 h5 => hg _ _ _ (h.good p t v n h1 h2 h3 h4 h5)⟩

/-- **A text put at its place.** -/
theorem Tab.put (h : Tab Good k keys vals) (hk : k ≤ 64) {t : BitVec 64} {v n : BitVec 32} (h0 : t ≠ 0#64)
    (hg : Good t v n) :
    Tab Good k (keys.set (slot k t) t) ((vals.set (2 * slot k t) v).set (2 * slot k t + 1) n) := by
  have hs := slot_lt hk t
  refine ⟨by rw [List.length_set]; exact h.lk, by simp only [List.length_set]; exact h.lv, ?_, ?_⟩
  · by_cases hz : slot k t = 0
    · rw [hz, List.getElem?_set_self (by rw [h.lk]; exact Nat.two_pow_pos k)]
      intro e
      exact h0 (Option.some.inj e)
    · rw [List.getElem?_set_ne hz]; exact h.zero
  · intro p t' v' n' h1 h2 h3 h4 h5
    by_cases hp : slot k t = p
    · subst hp
      rw [List.getElem?_set_self (by rw [h.lk]; exact hs)] at h1
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [h.lv]; omega)] at h4
      rw [List.getElem?_set_self (by rw [List.length_set, h.lv]; omega)] at h5
      rw [← Option.some.inj h1, ← Option.some.inj h4, ← Option.some.inj h5]
      exact hg
    · rw [List.getElem?_set_ne hp] at h1
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at h4
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at h5
      exact h.good p t' v' n' h1 h2 h3 h4 h5

/-- **The entry**: all keys 0 and then 1 at place 0; the values may be anything. `h1`: the text 1 is asked elsewhere. -/
theorem Tab.fresh (h1 : slot k 1#64 ≠ 0) (lv : vals.length = 2 * 2 ^ k) :
    Tab Good k ((List.replicate (2 ^ k) 0#64).set 0 1#64) vals := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  refine ⟨by simp, lv, ?_, ?_⟩
  · rw [List.getElem?_set_self (by simpa using hpos)]
    intro e
    exact absurd (Option.some.inj e) (by decide)
  · intro p t v n h2 h3 h4 _ _
    exfalso
    by_cases hp : p = 0
    · subst hp
      rw [List.getElem?_set_self (by simpa using hpos)] at h2
      rw [← Option.some.inj h2] at h4
      exact h1 h4
    · rw [List.getElem?_set_ne (Ne.symm hp), List.getElem?_replicate] at h2
      split at h2
      · exact h3 (Option.some.inj h2).symm
      · exact absurd h2 (by simp)

/-! ## A table with masks: one word of 32 bits more at each place -/

/-- The invariant of a table that keeps a mask beside each place, in a list of its own. -/
structure MTab (Good : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → Prop) (k : Nat) (keys : List (BitVec 64)) (vals masks : List (BitVec 32)) : Prop where
  lk : keys.length = 2 ^ k
  lv : vals.length = 2 * 2 ^ k
  lm : masks.length = 2 ^ k
  zero : keys[0]? ≠ some 0#64
  good : ∀ (p : Nat) (t : BitVec 64) (v n m : BitVec 32), keys[p]? = some t → t ≠ 0#64 → slot k t = p →
    vals[2 * p]? = some v → vals[2 * p + 1]? = some n → masks[p]? = some m → Good t v n m

section
variable {Good Good' : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → Prop} {k : Nat} {keys : List (BitVec 64)} {vals masks : List (BitVec 32)}

/-- **A text that meets the key at its place**, with the mask there. -/
theorem MTab.look (h : MTab Good k keys vals masks) {t : BitVec 64} {v n m : BitVec 32} (hk : keys[slot k t]? = some t)
    (hv : vals[2 * slot k t]? = some v) (hn : vals[2 * slot k t + 1]? = some n) (hm : masks[slot k t]? = some m) : Good t v n m := by
  refine h.good _ t v n m hk ?_ rfl hv hn hm
  rintro rfl
  rw [slot_zero] at hk
  exact h.zero hk

theorem MTab.mono (h : MTab Good k keys vals masks) (hg : ∀ t v n m, Good t v n m → Good' t v n m) : MTab Good' k keys vals masks :=
  ⟨h.lk, h.lv, h.lm, h.zero, fun p t v n m h1 h2 h3 h4 h5 h6 => hg _ _ _ _ (h.good p t v n m h1 h2 h3 h4 h5 h6)⟩

/-- **A text put at its place**, its mask with it. -/
theorem MTab.put (h : MTab Good k keys vals masks) (hk : k ≤ 64) {t : BitVec 64} {v n m : BitVec 32} (h0 : t ≠ 0#64) (hg : Good t v n m) :
    MTab Good k (keys.set (slot k t) t) ((vals.set (2 * slot k t) v).set (2 * slot k t + 1) n) (masks.set (slot k t) m) := by
  have hs := slot_lt hk t
  refine ⟨by rw [List.length_set]; exact h.lk, by simp only [List.length_set]; exact h.lv, by rw [List.length_set]; exact h.lm, ?_, ?_⟩
  · by_cases hz : slot k t = 0
    · rw [hz, List.getElem?_set_self (by rw [h.lk]; exact Nat.two_pow_pos k)]
      intro e
      exact h0 (Option.some.inj e)
    · rw [List.getElem?_set_ne hz]; exact h.zero
  · intro p t' v' n' m' h1 h2 h3 h4 h5 h6
    by_cases hp : slot k t = p
    · subst hp
      rw [List.getElem?_set_self (by rw [h.lk]; exact hs)] at h1
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [h.lv]; omega)] at h4
      rw [List.getElem?_set_self (by rw [List.length_set, h.lv]; omega)] at h5
      rw [List.getElem?_set_self (by rw [h.lm]; exact hs)] at h6
      rw [← Option.some.inj h1, ← Option.some.inj h4, ← Option.some.inj h5, ← Option.some.inj h6]
      exact hg
    · rw [List.getElem?_set_ne hp] at h1
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at h4
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at h5
      rw [List.getElem?_set_ne hp] at h6
      exact h.good p t' v' n' m' h1 h2 h3 h4 h5 h6

/-- **The entry**: the masks may be anything. -/
theorem MTab.fresh (h1 : slot k 1#64 ≠ 0) (lv : vals.length = 2 * 2 ^ k) (lm : masks.length = 2 ^ k) :
    MTab Good k ((List.replicate (2 ^ k) 0#64).set 0 1#64) vals masks := by
  have h := Tab.fresh (Good := fun _ _ _ => False) h1 lv
  exact ⟨h.lk, h.lv, lm, h.zero, fun p t v n m a1 a2 a3 a4 a5 _ => (h.good p t v n a1 a2 a3 a4 a5).elim⟩

end

/-! ## A number's text, of any length from one digit on -/

/-- The first `n` bytes of `L` are the digits of `v`, without a leading zero but for `0` itself. -/
structure NumAt (L : List (BitVec 8)) (n v : Nat) : Prop where
  pos : 1 ≤ n
  bytes : bytesU (L.take n) = digitsN n v
  lt : v < 10 ^ n
  lead : n = 1 ∨ 10 ^ (n - 1) ≤ v

theorem _root_.ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.numAt {L : List (BitVec 8)} {n v : Nat}
    (h : ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN L n v) : NumAt L n v :=
  ⟨by have := h.1; omega, h.2.2.1, h.2.2.2.2, Or.inr h.2.2.2.1⟩

theorem NumAt.no_lf {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) : 0x0A#8 ∉ L.take n := by
  intro hm
  apply lf_not_mem_digitsN n v
  rw [← h.bytes]
  exact List.mem_map_of_mem hm

/-- **Followed by a byte that is neither a digit nor LF it is the number con-leche reads.** -/
theorem NumAt.resolve {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) (hlen : n < L.length)
    (hc : ConLeche.Json.isDigit (UInt8.ofBitVec (L[n]'hlen)) = false) (hnl : L[n]'hlen ≠ 0x0A#8) :
    ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n) := by
  have hno := h.no_lf
  have hne : ∀ j (hj : j < n + 1), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    by_cases hjn : j = n
    · subst hjn; exact hnl he
    · apply hno
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp [List.getElem_take, he]⟩
  have hsplit := ConLecheX86.Prove.F1.line_drop (k := n + 1) (by omega) hne
  have hlen' : n < (line L).length := by
    rw [hsplit, List.length_append, ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  have hget : (line L)[n]? = some (UInt8.ofBitVec L[n]) := by
    rw [hsplit, List.getElem?_append_left (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega)]
    simp [bytesU]
  have hget' : (line L)[n]'hlen' = UInt8.ofBitVec L[n] := by
    rw [List.getElem?_eq_getElem hlen'] at hget; exact Option.some.inj hget
  have htake : (line L).take n = digitsN n v := by
    rw [hsplit, List.take_append_of_le_length (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega),
      ← h.bytes]
    simp [bytesU, List.take_take]
  by_cases hz : 10 ^ (n - 1) ≤ v
  · exact parse_hitN h.pos hz h.lt htake hlen' (by rw [hget']; exact hc)
  · have hn1 : n = 1 := h.lead.resolve_right hz
    subst hn1
    have hv : v = 0 := by simpa using hz
    subst hv
    have hd : digitsN 1 0 = [0x30] := by decide
    rw [hd] at htake
    have hr : ConLeche.Json.NoDigitHead ((line L).drop 1) := by
      intro c hm hdc
      rw [List.head?_drop, List.getElem?_eq_getElem hlen'] at hm
      have hce : (line L)[1]'hlen' = c := Option.some.inj (Option.mem_def.1 hm)
      rw [← hce, ← ConLeche.Json.isDigit_iff, hget'] at hdc
      rw [hdc] at hc
      exact Bool.noConfusion hc
    have e := ConLeche.Json.parseNumber_complete (.nonneg .zero) hr
    rw [← htake, List.take_append_drop] at e
    exact e

/-- `Good` for ids: below the count `c`, with the handle that the map `m` has for it. -/
def NumGood (c : Nat) (m : Nat → BitVec 32) (t : BitVec 64) (v n : BitVec 32) : Prop :=
  ∃ (d i : Nat) (l : List (BitVec 8)), t = wordOfBytes .W64 l ∧ l.length = 8 ∧ d ≤ 8 ∧ n = BitVec.ofNat 32 d ∧
    NumAt l d i ∧ i < c ∧ v = m i

theorem NumGood.mono {c c' : Nat} {m m' : Nat → BitVec 32} (hc : c ≤ c') (hm : ∀ i, i < c → m' i = m i) {t : BitVec 64}
    {v n : BitVec 32} (h : NumGood c m t v n) : NumGood c' m' t v n := by
  obtain ⟨d, i, l, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨d, i, l, h1, h2, h3, h4, h5, by omega, by rw [hm i h6]; exact h7⟩

/-- A number's text is not the word 0. -/
theorem NumAt.word_ne {l : List (BitVec 8)} (hl : l.length = 8) {n v : Nat} (h : NumAt l n v) :
    wordOfBytes .W64 l ≠ 0#64 := by
  intro h0
  have hb := byteAt_wob hl (k := 0) (by decide)
  rw [h0] at hb
  have hz : l[0]'(by omega) = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [← hb]
    decide
  have hmem : UInt8.ofBitVec (l[0]'(by omega)) ∈ digitsN n v := by
    rw [← h.bytes, bytesU]
    refine List.mem_map_of_mem ?_
    rw [List.mem_iff_getElem]
    exact ⟨0, by simp; have := h.pos; omega, by simp⟩
  have hd := isDigit_of_mem_digitsN hmem
  rw [hz] at hd
  exact absurd hd.1 (by decide)

/-- **What a hit in a table of ids says about the line**: at `o` stands an id below `c`, `v` is its handle, `n` its
number of digits. The byte behind it is still to be seen (a ninth digit). -/
theorem NumGood.at {c : Nat} {m : Nat → BitVec 32} {L : List (BitVec 8)} {o : Nat} {v n : BitVec 32}
    (hL : o + 8 ≤ L.length) (h : NumGood c m (win L o) v n) :
    ∃ d i : Nat, d ≤ 8 ∧ n = BitVec.ofNat 32 d ∧ NumAt (L.drop o) d i ∧ i < c ∧ v = m i := by
  obtain ⟨d, i, l, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have he : (L.drop o).take 8 = l := wob_inj (by simp; omega) h2 h1
  refine ⟨d, i, h3, h4, ⟨h5.pos, ?_, h5.lt, h5.lead⟩, h6, h7⟩
  rw [← h5.bytes, ← he, List.take_take, show min d 8 = d by omega]

/-- What the routine puts in: the id just read at `o`, of at most eight digits. -/
theorem NumAt.good {c : Nat} {m : Nat → BitVec 32} {L : List (BitVec 8)} {o d i : Nat} (hL : o + 8 ≤ L.length)
    (hd : d ≤ 8) (h : NumAt (L.drop o) d i) (hi : i < c) :
    NumGood c m (win L o) (m i) (BitVec.ofNat 32 d) ∧ win L o ≠ 0#64 := by
  have h' : NumAt ((L.drop o).take 8) d i :=
    ⟨h.pos, by rw [List.take_take, show min d 8 = d by omega]; exact h.bytes, h.lt, h.lead⟩
  exact ⟨⟨d, i, _, rfl, by simp; omega, hd, rfl, h', hi, rfl⟩, h'.word_ne (by simp; omega)⟩

/-- A number con-leche reads at `L`, as `NumAt`; `h0`: it does not begin with a minus (`-0` is a number too). -/
theorem NumAt.of_parse {L : List (BitVec 8)} {n v : Nat}
    (hp : ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n)) (hn : n ≤ L.length)
    (hno : 0x0A#8 ∉ L.take n) (h0 : L[0]? ≠ some 0x2D#8) : NumAt L n v := by
  by_cases hv : 1 ≤ v
  · obtain ⟨h1, h2, h3, h4⟩ := parse_digitsN hp hn hno hv
    exact ⟨h4, h1, h3, Or.inr h2⟩
  · have hv0 : v = 0 := by omega
    subst hv0
    obtain ⟨s, hs, hst, _⟩ := ConLeche.Json.parseNumber_sound hp
    have hsplit := ConLecheX86.Prove.F1.line_drop hn
      (ConLecheX86.Hand.Prove.F1.PsLinesPredict.ne_lf_of_not_mem_take hn hno)
    have hnl : n ≤ (line L).length := by
      rw [hsplit, List.length_append, ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
    have hsl : s.length = n := by
      have := congrArg List.length hs
      simp only [List.length_append, List.length_drop] at this
      omega
    have htake : s = bytesU (L.take n) := by
      have e1 : (line L).take n = s := by rw [hs, List.take_left' hsl]
      have e2 : (line L).take n = bytesU (L.take n) := by
        rw [hsplit, List.take_left' (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega)]
      rw [← e1, e2]
    generalize hz : ((0 : Nat) : Int) = z at hst
    cases hst with
    | neg hi =>
      exfalso
      apply h0
      have h1 := congrArg List.head? htake
      rw [List.head?_cons] at h1
      cases L with
      | nil => simp [bytesU] at h1
      | cons b L' =>
        cases n with
        | zero => simp [bytesU] at h1
        | succ n =>
          simp only [bytesU, List.take_succ_cons, List.map_cons, List.head?_cons, Option.some.injEq] at h1
          rw [List.getElem?_cons_zero]
          have h2 := congrArg UInt8.toBitVec h1
          exact congrArg some h2.symm
    | @nonneg _ m hi =>
      have hm : m = 0 := by omega
      cases hi with
      | zero =>
        have hn1 : n = 1 := by simpa using hsl.symm
        subst hn1
        exact ⟨Nat.le_refl 1, by rw [← htake]; decide, by decide, Or.inl rfl⟩
      | @digits d ds hd1 hd2 hds =>
        exfalso
        have hge := ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsValue_ge (ds := ds) hd1
        have h10 : 0 < 10 ^ ds.length := Nat.pos_of_ne_zero (by simp)
        rw [hm] at hge
        omega

end ConLecheX86.F2.Prove.F1.PsLines2
