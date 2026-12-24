import ConLecheX86.F2.Prove.Lvl.Nf.Frame
import ConLecheX86.M1.LinkHC
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf

namespace ConLecheX86.F2.Prove.Lvl.Nf

theorem home_lt (h : Nat) : home h < 2048 := by
  unfold home; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (BitVec.ofNat 64 h * 11400714819323198485#64).isLt
  omega

/-- A level's handle is a 32-bit number. -/
theorem decodeL_lt32 {st : Store} (hwf : st.WF) {u : Handle} {l : Level} (h : st.decodeL u = some l) : u < 2 ^ 32 := by
  rcases hn : st.node? u with _ | v
  · exfalso
    rw [ConLecheX86.Model.Store.decodeL] at h
    simp [ConLecheX86.Model.Store.viewL?, hn] at h
  · exact (handle_bounds hwf hn).2

theorem nodup_le : ∀ {l m : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, h, hs => by
    have ha := hs a (List.mem_cons_self ..)
    have h1 := List.nodup_cons.mp h
    have := nodup_le (l := l) (m := m.erase a) h1.2 (fun x hx => (List.mem_erase_of_ne (by rintro rfl; exact h1.1 hx)).mpr (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at this
    have h2 := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

section
variable {st : Store} {bits : List (BitVec 64)} {tab : List (BitVec 32)} {memo : List (Level × Nat × Nat)}

/-- **A free place is met before 2,048 steps.** -/
theorem TabOK.free (hT : TabOK st bits tab memo) {a d : Nat} (h : ∀ j, j < d → taken bits ((a + j) % 2048) = true) : d < 2048 := by
  rcases Nat.lt_or_ge d 2048 with hd | hd
  · exact hd
  exfalso
  obtain ⟨sl, -, hs, -, hl, -⟩ := hT.slots
  have h1 : ((List.range 2048).map fun j => (a + j) % 2048).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro x y hx hy hne e
    have := List.mem_range.mp hx; have := List.mem_range.mp hy
    exact hne (by omega)
  have h2 := nodup_le h1 (m := sl) (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    exact (hs _ (Nat.mod_lt _ (by decide))).mp (h j (by omega)))
  rw [List.length_map, List.length_range, hl] at h2
  have := hT.most
  omega

/-- The entries as pairs of a place and a kept list. -/
theorem zip_of_left {sl : List Nat} (hl : sl.length = memo.length) {i : Nat} (hi : i ∈ sl) : ∃ q ∈ memo, (i, q) ∈ sl.zip memo := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
  have hn' : n < memo.length := hl ▸ hn
  refine ⟨memo[n], List.getElem_mem hn', ?_⟩
  exact List.mem_of_getElem? (i := n) (by rw [List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn'⟩)

theorem zip_of_right {sl : List Nat} (hl : sl.length = memo.length) {q : Level × Nat × Nat} (hq : q ∈ memo) : ∃ i ∈ sl, (i, q) ∈ sl.zip memo := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hq
  have hn' : n < sl.length := hl ▸ hn
  refine ⟨sl[n], List.getElem_mem hn', ?_⟩
  exact List.mem_of_getElem? (i := n) (by rw [List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem hn', List.getElem?_eq_getElem hn⟩)

/-- One list a level: the look-up finds it. -/
theorem look_of_mem : ∀ {memo : List (Level × Nat × Nat)}, (memo.map (·.1)).Nodup → ∀ {q : Level × Nat × Nat}, q ∈ memo → look memo q.1 = some q.2
  | [], _, _, h => by cases h
  | p :: memo, hn, q, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold look
    rw [List.find?_cons]
    by_cases e : p.1 = q.1
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact absurd (List.mem_map.mpr ⟨q, h, e.symm⟩) hn.1
    · have h' : q ∈ memo := by
        rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl e
        · exact h
      have he : (p.1 == q.1) = false := by simpa using e
      simp only [he]
      exact look_of_mem hn.2 h'

theorem mem_of_look {l : Level} {r : Nat × Nat} (h : look memo l = some r) : (l, r) ∈ memo := by
  unfold look at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.find?_some hq
  have h2 := List.mem_of_find?_eq_some hq
  have h3 : q.1 = l := by simpa using h1
  subst h3; exact h2

/-- **A taken place with the handle holds the level's list.** -/
theorem TabOK.hit (hT : TabOK st bits tab memo) {i h : Nat} {l : Level} (hi : i < 2048) (ht : taken bits i = true) (hh : (tab.getD (4 * i) 0#32).toNat = h)
    (hl : st.decodeL h = some l) :
    ∃ f e, look memo l = some (f, e) ∧ (tab.getD (4 * i + 2) 0#32).toNat = 33096 + 40 * f ∧ (tab.getD (4 * i + 3) 0#32).toNat = 33096 + 40 * e ∧ f ≤ e ∧ e ≤ 5200 := by
  obtain ⟨sl, -, hs, -, hlen, hen, -⟩ := hT.slots
  obtain ⟨q, hq, hz⟩ := zip_of_left hlen ((hs i hi).mp ht)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hen _ hz
  rw [hh, hl] at h1
  obtain rfl := Option.some.inj h1
  exact ⟨q.2.1, q.2.2, look_of_mem hT.keys hq, h2, h3, h4, h5⟩

/-- **A free place on the way: the level has no list.** -/
theorem TabOK.miss (hwf : st.WF) (hT : TabOK st bits tab memo) {h d : Nat} {l : Level} (hl : st.decodeL h = some l) (hd : d < 2048)
    (hj : ∀ j, j < d → taken bits ((home h + j) % 2048) = true ∧ (tab.getD (4 * ((home h + j) % 2048)) 0#32).toNat ≠ h) (hf : taken bits ((home h + d) % 2048) = false) :
    look memo l = none := by
  cases hk : look memo l with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨sl, -, hs, hlt, hlen, hen, hway⟩ := hT.slots
    obtain ⟨i, hi, hz⟩ := zip_of_right hlen (mem_of_look hk)
    obtain ⟨h1, -⟩ := hen _ hz
    have he : (tab.getD (4 * i) 0#32).toNat = h := decodeL_inj hwf h1 hl
    obtain ⟨d', hd', hdl, hw⟩ := hway i hi
    rw [he] at hd' hw
    rcases Nat.lt_trichotomy d' d with h2 | h2 | h2
    · exact (hj d' h2).2 (by rw [← hd']; exact he)
    · subst h2
      rw [← hd', (hs i (hlt i hi)).mpr hi] at hf; cases hf
    · rw [hw d h2] at hf; cases hf

end

end ConLecheX86.F2.Prove.Lvl.Nf
