import ConLecheX86.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL)
open ConLecheX86.F2.Prove.Lvl.LvlC (lput)

namespace ConLecheX86.F2.Prove.View

set_option linter.unusedSectionVars false

variable [XHost]

theorem lkeep_entry_of_node? {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  have hv' : st.nodes[h]?.map Entry.node = some v := hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv'; simp at hv'
  · rw [he] at hv'; exact ⟨ent, rfl, by simpa using hv'⟩

/-- A level node is a FIXED node of T_GEN, hence no variable-size chunk. -/
theorem lkeep_genVar_l (l : NodeL) : genVar (Node.l l) = false :=
  gen_genFixed_genVar (v := Node.l l) rfl

/-- **`WF2.apart` as a fact about natural numbers**, in units. -/
theorem lkeep_apart {st : Store} (hwf : st.WF2) {a b : Nat} {ea eb : Entry}
    (ha : st.nodes[a]? = some ea) (hb : st.nodes[b]? = some eb) (hab : a < b) :
    a + ea.node.units ≤ b :=
  hwf.apart a ea b eb ha hb hab

theorem lput_ne {us : List (BitVec 32)} {h v j : Nat} (hj : j ≠ h + 4) :
    (lput us h v).getD j 0#32 = us.getD j 0#32 := by
  unfold lput
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]

/-! ## The one unit fact -/

/-- **A unit inside a live node is not the lsimp cell of a level node**, except unit 4 of that very node: the
nodes do not overlap (`WF2.apart`) and a level node has 6 units. `h4` discharges the one remaining case. -/
theorem lkeep_ne {st : Store} (hwf : st.WF2) {g k w : Nat} {entg entk : Entry} {l : NodeL}
    (hg : st.nodes[g]? = some entg) (hk : st.nodes[k]? = some entk) (hkn : entk.node = .l l)
    (hw : w < entg.node.units) (h4 : g = k → w ≠ 4) : g + w ≠ k + 4 := by
  intro heq
  have hk6 : entk.node.units = 6 := by rw [hkn]; rfl
  rcases Nat.lt_trichotomy g k with hlt | he | hgt
  · have := lkeep_apart hwf hg hk hlt
    omega
  · exact h4 he (by omega)
  · have := lkeep_apart hwf hk hg hgt
    omega

/-- The same, as the agreement of the units `lput` leaves alone. -/
theorem lkeep_word {st : Store} (hwf : st.WF2) (us : List (BitVec 32)) (m : Nat) {g k w : Nat}
    {entg entk : Entry} {l : NodeL} (hg : st.nodes[g]? = some entg) (hk : st.nodes[k]? = some entk)
    (hkn : entk.node = .l l) (hw : w < entg.node.units) (h4 : g = k → w ≠ 4) :
    (lput us k m).getD (g + w) 0#32 = us.getD (g + w) 0#32 :=
  lput_ne (lkeep_ne hwf hg hk hkn hw h4)

/-- The two units of word `i` of a live node survive the lsimp write (not word 2 of the level node itself). -/
theorem lkeep_u64 {st : Store} (hwf : st.WF2) (us : List (BitVec 32)) (m : Nat) {g k i : Nat}
    {entg entk : Entry} {l : NodeL} (hg : st.nodes[g]? = some entg) (hk : st.nodes[k]? = some entk)
    (hkn : entk.node = .l l) (hw : 2 * i + 1 < entg.node.units) (h2 : g = k → i ≠ 2) :
    u64At (lput us k m) (g + 2 * i) = u64At us (g + 2 * i) := by
  unfold u64At
  have e0 := lkeep_word hwf us m (w := 2 * i) hg hk hkn (by omega) (fun he => by have := h2 he; omega)
  have e1 := lkeep_word hwf us m (w := 2 * i + 1) hg hk hkn hw (fun he => by have := h2 he; omega)
  rw [← Nat.add_assoc] at e1
  rw [show (0 : BitVec 32) = 0#32 from rfl, e0, e1]

/-- A node that `genFixed` or `genVar` holds is not 12 bytes: its units are twice its words. -/
theorem lkeep_units_of_inGen {v : Node} (hv : genFixed v = true ∨ genVar v = true) : v.units = 2 * v.words := by
  have hs : v.small = false := by
    rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genFixed, genVar, Node.small]
  unfold Node.units; simp [hs]

/-! ## The payload units -/

/-- **The payload units T_GEN reads survive the lsimp write.** -/
theorem lkeep_payload {st : Store} (hwf : st.WF2) {us : List (BitVec 32)} {k : Nat} {l : NodeL}
    {entk : Entry} (hk : st.nodes[k]? = some entk) (hkn : entk.node = .l l) (hpay : PayloadOK2 st us)
    (m : Nat) : PayloadOK2 st (lput us k m) := by
  have hnk : st.node? k = some (Node.l l) := by
    show st.nodes[k]?.map Entry.node = some (Node.l l)
    rw [hk]
    exact congrArg some hkn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g v hv hf
    obtain ⟨ent, hent, hen⟩ := lkeep_entry_of_node? hv
    obtain ⟨h1, h3⟩ := hpay.fixW2 g v hv hf
    have hge2 : 2 ≤ v.words := gen_two_le_words v
    have hu := lkeep_units_of_inGen (Or.inl hf)
    refine ⟨?_, fun hkk => ?_⟩
    · have e := lkeep_u64 hwf us m (i := 1) hent hk hkn (by rw [hen, hu]; omega) (fun _ => by omega)
      rw [e]; exact h1
    · have h4 : v.words = 4 := gen_key3_words hkk
      have e := lkeep_u64 hwf us m (i := 3) hent hk hkn (by rw [hen, hu]; omega) (fun _ => by omega)
      rw [e]; exact h3 hkk
  ·
    intro g v hv hvar j hj
    obtain ⟨ent, hent, hen⟩ := lkeep_entry_of_node? hv
    have hc := gen_chunk_span hvar
    have hu := lkeep_units_of_inGen (Or.inr hvar)
    have hkey := hpay.key2 g v hv hvar j hj
    rw [lkeep_u64 hwf us m (i := genOff v + 1 + j) hent hk hkn (by rw [hen, hu]; omega) ?_]
    · exact hkey
    · intro hgk
      exfalso
      have hvl : v = Node.l l := by
        rw [hgk, hnk] at hv
        exact (Option.some.inj hv).symm
      rw [hvl, lkeep_genVar_l l] at hvar
      exact Bool.noConfusion hvar
  ·
    intro g n hv hbig
    obtain ⟨ent, hent, hen⟩ := lkeep_entry_of_node? hv
    obtain ⟨h1, h3⟩ := hpay.bigLink2 g n hv hbig
    have hw5 : (Node.e (.natLit n)).words = 5 + limbs n := by
      show (if n < 2 ^ 64 then 3 else 5 + limbs n) = 5 + limbs n
      split <;> omega
    have hu : (Node.e (.natLit n)).units = 2 * (5 + limbs n) := by
      rw [lkeep_units_of_inGen (Or.inr (by simp [genVar]; omega)), hw5]
    refine ⟨?_, ?_⟩
    · have e := lkeep_u64 hwf us m (i := 1) hent hk hkn (by rw [hen, hu]; omega) (fun _ => by omega)
      rw [e]; exact h1
    · have e := lkeep_u64 hwf us m (i := 3) hent hk hkn (by rw [hen, hu]; omega) (fun _ => by omega)
      rw [e]; exact h3
  ·
    intro g v hv
    obtain ⟨ent, hent, hen⟩ := lkeep_entry_of_node? hv
    have hb : NatBitOK ((us.getD g 0#32).setWidth 64) v := hpay.natBit2 g v hv
    have hne : (g : Nat) ≠ k + 4 := by
      have := lkeep_ne hwf (w := 0) hent hk hkn (by rw [hen]; exact Node.units_pos v) (fun _ => by omega)
      omega
    have hw : (lput us k m).getD g 0#32 = us.getD g 0#32 := lput_ne hne
    show NatBitOK (((lput us k m).getD g 0#32).setWidth 64) v
    rw [hw]
    exact hb

/-! ## The law -/

/-- **`LKeep` at the whole-state view, for a `WF2` store**: the memo write of `lvl_simplify` keeps the store's
other tables. -/
theorem lkeep_storeT_of_wf {st : Store} {img : StoreImg2} {vi : StoreTImg} {h v : Nat} (hwf : st.WF2)
    (hL : IsL st h) (hok : wT.ok st img vi) : wT.ok st { img with us := lput img.us h v } vi := by
  obtain ⟨ent, hent, l, hln⟩ := ConLecheX86.Prove.Lvl.LvlC.IsL.entry hL
  exact ⟨hok.1, hok.2.1, lkeep_payload hwf hent hln hok.2.2 v⟩

/-- **`LKeep wT`**, the instance every level theorem asks of the store's other tables. -/
theorem lkeep_storeT : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep wT :=
  fun hwf hL hok => lkeep_storeT_of_wf hwf hL hok

end ConLecheX86.F2.Prove.View
