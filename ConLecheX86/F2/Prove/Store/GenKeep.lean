import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.Prove.Store.GenKeep

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

/-- Two live nodes of a well-formed store do not overlap, in units. -/
theorem gen_apart2 {st : Store} (hwf : st.WF2) {a b : Nat} {v w : Node} (ha : st.node? a = some v)
    (hb : st.node? b = some w) (hlt : a < b) : a + v.units ≤ b := by
  unfold Store.node? at ha hb
  obtain ⟨e1, he1, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨e2, he2, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact hwf.apart a e1 b e2 he1 he2 hlt

/-- A unit inside one live node is not a unit inside another. -/
theorem gen_inside_ne2 {st : Store} (hwf : st.WF2) {a b : Nat} {v w : Node} (ha : st.node? a = some v)
    (hb : st.node? b = some w) (hne : a ≠ b) {i j : Nat} (hi : i < v.units) (hj : j < w.units) :
    a + i ≠ b + j := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := gen_apart2 hwf ha hb h; omega
  · have := gen_apart2 hwf hb ha h; omega

/-- A node that is not 12 bytes takes twice its word count in units. -/
theorem units_of_not_small2 {v : Node} (hs : v.small = false) : v.units = 2 * v.words := by
  unfold Node.units; rw [hs]; rfl

/-- **A write of one unit of a word that `PayloadOK2` does not read keeps `PayloadOK2`**: unit `h + 2j` or
`h + 2j + 1` of a live node `h` that is not 12 bytes, with `FreeWord v j`. -/
theorem PayloadOK2.set_free_unit {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (hp : PayloadOK2 st us)
    {h : Handle} {v : Node} (hv : st.node? h = some v) (hs : v.small = false) {j : Nat} (hj : FreeWord v j)
    {m : Nat} (hm : m = h + 2 * j ∨ m = h + 2 * j + 1) (x : BitVec 32) :
    PayloadOK2 st (us.set m x) := by
  have hvu := units_of_not_small2 hs
  have hjl := hj.lt
  have key : ∀ (b : Nat) (u : Node) (i : Nat), st.node? b = some u → i < u.units →
      (b = h → i ≠ 2 * j ∧ i ≠ 2 * j + 1) → (us.set m x).getD (b + i) 0 = us.getD (b + i) 0 := by
    intro b u i hb hi hbi
    apply getD_set_ne2
    by_cases hbh : b = h
    · subst hbh; have := hbi rfl; omega
    · have hne := gen_inside_ne2 hwf hv hb (Ne.symm hbh) (i := m - h) (j := i) (by omega) hi
      omega
  have key64 : ∀ (b : Nat) (u : Node) (k p : Nat), st.node? b = some u → p = b + 2 * k →
      2 * k + 1 < u.units → (b = h → k ≠ j) → u64At (us.set m x) p = u64At us p := by
    intro b u k p hb hpk hk hbk
    subst hpk
    unfold u64At
    have e1 : b + 2 * k + 1 = b + (2 * k + 1) := by omega
    rw [e1, key b u (2 * k + 1) hb hk (fun e => by have := hbk e; omega),
      key b u (2 * k) hb (by omega) (fun e => by have := hbk e; omega)]
  have hw2 := gen_two_le_words
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b u hb hf
    have hin : inGen u = true := by simp [inGen, hf]
    have hus : u.units = 2 * u.words := by
      unfold Node.units
      have : u.small = false := by
        rcases u with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
          simp_all [inGen, genFixed, genVar, Node.small]
      rw [this]; rfl
    obtain ⟨h1, h3⟩ := hp.fixW2 b u hb hf
    refine ⟨?_, fun hk => ?_⟩
    · rw [key64 b u 1 (b + 2) hb (by omega) (by have := hw2 u; omega)
        (fun e => by subst e; rw [hv] at hb; cases hb; exact (hj.fix hf).1.symm)]
      exact h1
    · rw [key64 b u 3 (b + 6) hb (by omega) (by rw [hus, gen_key3_words hk]; decide)
        (fun e => by subst e; rw [hv] at hb; cases hb; exact ((hj.fix hf).2 hk).symm)]
      exact h3 hk
  · intro b u hb hvar i hi
    have hspan := gen_chunk_span hvar
    have hus : u.units = 2 * u.words := by
      unfold Node.units
      have : u.small = false := by
        rcases u with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
          simp_all [genVar, Node.small]
      rw [this]; rfl
    rw [key64 b u (genOff u + 1 + i) _ hb rfl (by omega)
      (fun e => by subst e; rw [hv] at hb; cases hb; have := hj.var hvar; omega)]
    exact hp.key2 b u hb hvar i hi
  · intro b k hb hk
    have hw : 5 ≤ (Node.e (.natLit k)).words := by
      simp only [Node.words]; split <;> omega
    have hus : (Node.e (.natLit k)).units = 2 * (Node.e (.natLit k)).words := rfl
    obtain ⟨h1, h3⟩ := hp.bigLink2 b k hb hk
    exact ⟨by
        rw [key64 b _ 1 (b + 2) hb (by omega) (by omega) (fun e => by
          subst e; rw [hv] at hb; cases hb; exact (hj.big k rfl hk).1.symm)]
        exact h1,
      by
        rw [key64 b _ 3 (b + 6) hb (by omega) (by omega) (fun e => by
          subst e; rw [hv] at hb; cases hb; exact (hj.big k rfl hk).2.symm)]
        exact h3⟩
  · intro b u hb
    have := hp.natBit2 b u hb
    have e : hdrAt (us.set m x) b = hdrAt us b := by
      unfold hdrAt
      have := key b u 0 hb (Node.units_pos u)
        (fun e => by subst e; have := hj.ne0; omega)
      rw [Nat.add_zero] at this
      rw [this]
    rw [e]; exact this

/-- **A write of one unit of word 2 of a live name node keeps `PayloadOK2`**. -/
theorem PayloadOK2.set_name2_unit {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (hp : PayloadOK2 st us)
    {h : Handle} {n : NodeN} (hv : st.node? h = some (.n n)) {m : Nat} (hm : m = h + 4 ∨ m = h + 5)
    (x : BitVec 32) :
    PayloadOK2 st (us.set m x) :=
  hp.set_free_unit hwf hv rfl (freeWord_two (Or.inl ⟨n, rfl⟩)) (by omega) x

end ConLecheX86.Prove.Store
