import ConLecheX86.F2.Prove.F1.PsLines2Tab

open Kraken.X64
open X86WP.Heap

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The eight bytes `t` begin with a number of the grammar of `n` digits, at most seven. -/
def KnGood (t : BitVec 64) (n : BitVec 32) : Prop :=
  ∃ (d i : Nat) (l : List (BitVec 8)), t = wordOfBytes .W64 l ∧ l.length = 8 ∧ d ≤ 7 ∧ n = BitVec.ofNat 32 d ∧ NumAt l d i

/-- The table's invariant, between two calls and inside one. -/
structure KnTab (ks : List (BitVec 64)) (ns : List (BitVec 32)) : Prop where
  lk : ks.length = 4096
  ln : ns.length = 4096
  good : ∀ (p : Nat) (t : BitVec 64) (n : BitVec 32), ks[p]? = some t → t ≠ 0#64 → slot 12 t = p → ns[p]? = some n → KnGood t n

variable {ks : List (BitVec 64)} {ns : List (BitVec 32)}

/-- **The start**: all bytes 0. -/
theorem KnTab.zero : KnTab (List.replicate 4096 0#64) (List.replicate 4096 0#32) :=
  ⟨List.length_replicate, List.length_replicate, fun p t n h1 h2 _ _ => by
    rw [List.getElem?_replicate] at h1
    split at h1
    · exact absurd (Option.some.inj h1).symm h2
    · exact absurd h1 (by simp)⟩

/-- **The entry**: the key 1 at place 0; the text 1 is asked at another place. -/
theorem KnTab.one (h : KnTab ks ns) : KnTab (ks.set 0 1#64) ns ∧ (ks.set 0 1#64)[0]? ≠ some 0#64 := by
  refine ⟨⟨by rw [List.length_set]; exact h.lk, h.ln, fun p t n h1 h2 h3 h4 => ?_⟩, ?_⟩
  · by_cases hp : p = 0
    · subst hp
      rw [List.getElem?_set_self (by rw [h.lk]; decide)] at h1
      rw [← Option.some.inj h1, slot_one12] at h3
      exact absurd h3 (by decide)
    · rw [List.getElem?_set_ne (Ne.symm hp)] at h1
      exact h.good p t n h1 h2 h3 h4
  · rw [List.getElem?_set_self (by rw [h.lk]; decide)]
    intro e
    exact absurd (Option.some.inj e) (by decide)

/-- **A text that meets the key at its place.** -/
theorem KnTab.look (h : KnTab ks ns) (h0 : ks[0]? ≠ some 0#64) {t : BitVec 64} {n : BitVec 32} (hk : ks[slot 12 t]? = some t)
    (hn : ns[slot 12 t]? = some n) : KnGood t n := by
  refine h.good _ t n hk ?_ rfl hn
  rintro rfl
  rw [slot_zero] at hk
  exact h0 hk

/-- **A text put at its place.** -/
theorem KnTab.put (h : KnTab ks ns) (h0 : ks[0]? ≠ some 0#64) {t : BitVec 64} {n : BitVec 32} (ht : t ≠ 0#64) (hg : KnGood t n) :
    KnTab (ks.set (slot 12 t) t) (ns.set (slot 12 t) n) ∧ (ks.set (slot 12 t) t)[0]? ≠ some 0#64 := by
  have hs : slot 12 t < 4096 := slot_lt (k := 12) (by decide) t
  refine ⟨⟨by rw [List.length_set]; exact h.lk, by rw [List.length_set]; exact h.ln, fun p t' n' h1 h2 h3 h4 => ?_⟩, ?_⟩
  · by_cases hp : slot 12 t = p
    · subst hp
      rw [List.getElem?_set_self (by rw [h.lk]; exact hs)] at h1
      rw [List.getElem?_set_self (by rw [h.ln]; exact hs)] at h4
      rw [← Option.some.inj h1, ← Option.some.inj h4]
      exact hg
    · rw [List.getElem?_set_ne hp] at h1
      rw [List.getElem?_set_ne hp] at h4
      exact h.good p t' n' h1 h2 h3 h4
  · by_cases hz : slot 12 t = 0
    · rw [hz, List.getElem?_set_self (by rw [h.lk]; decide)]
      intro e
      exact ht (Option.some.inj e)
    · rw [List.getElem?_set_ne hz]; exact h0

/-- **What a hit says about the line**: at `o` stands a number of the grammar of `n` digits. -/
theorem KnGood.at {L : List (BitVec 8)} {o : Nat} {n : BitVec 32} (hL : o + 8 ≤ L.length) (h : KnGood (win L o) n) :
    ∃ d i : Nat, d ≤ 7 ∧ n = BitVec.ofNat 32 d ∧ NumAt (L.drop o) d i := by
  obtain ⟨d, i, l, h1, h2, h3, h4, h5⟩ := h
  have he : (L.drop o).take 8 = l := wob_inj (by simp; omega) h2 h1
  refine ⟨d, i, h3, h4, ⟨h5.pos, ?_, h5.lt, h5.lead⟩⟩
  rw [← h5.bytes, ← he, List.take_take, show min d 8 = d by omega]

/-- What the routine puts in: the number just counted at `o`, of at most seven digits. -/
theorem NumAt.kn {L : List (BitVec 8)} {o d i : Nat} (hL : o + 8 ≤ L.length) (hd : d ≤ 7) (h : NumAt (L.drop o) d i) :
    KnGood (win L o) (BitVec.ofNat 32 d) ∧ win L o ≠ 0#64 := by
  have h' : NumAt ((L.drop o).take 8) d i :=
    ⟨h.pos, by rw [List.take_take, show min d 8 = d by omega]; exact h.bytes, h.lt, h.lead⟩
  exact ⟨⟨d, i, _, rfl, by simp; omega, hd, rfl, h'⟩, h'.word_ne (by simp; omega)⟩

end ConLecheX86.F2.Prove.F1.PsLines2
