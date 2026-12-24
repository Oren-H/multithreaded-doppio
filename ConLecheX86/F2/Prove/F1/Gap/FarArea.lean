import ConLecheX86.F2.Prove.F1.Gap.View

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdImg)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots slots_getD slots_length)

namespace ConLecheX86.F2.Prove.F1.Gap

/-! ## The law at a stream's two ends -/

theorem getD_take {ws : List (BitVec 64)} {n i : Nat} (h : i < n) : (ws.take n).getD i 0#64 = ws.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

/-- Slots whose second word is 0 are empty. -/
theorem slots_free {cs : Chunks} {ws : List (BitVec 64)} {N : Nat} (hl : ws.length = 2 * N) (h : AreaFree ws) : slots (dec cs) ws = List.replicate N none := by
  apply List.ext_getElem (by rw [slots_length hl, List.length_replicate])
  intro s h1 h2
  rw [slots_length hl] at h1
  have h3 := slots_getD (dec := dec cs) (s := s) (ws := ws) (by lia)
  rw [dec_none.mpr (h s (by lia)), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [slots_length hl]; exact h1), Option.getD_some] at h3
  rw [h3, List.getElem_replicate]

theorem turn_seen (ids : IdImg) (κ : Nat) : (farAt (turnFars ids) κ).seen = [] := by
  unfold farAt turnFars
  split; · rfl
  split; · rfl
  split <;> rfl

/-- **At a stream's start** the empty list is lawful. -/
theorem farOK_begin {p : PState} {m : RenMap} {img : StoreImg2} {ids : IdImg} (h : GapOK p m img ids false) (cs : Chunks) {F : FarImg} {e : Nat} (he : e ≤ 28)
    (hl : F.ws.length = 2 * 2 ^ e) (hm : F.mask = BitVec.ofNat 64 (2 ^ e - 1)) (hr : F.room.toNat < 2 ^ e ∨ e = 0) (hN : F.cN = 0#64) (hL : F.cL = 0#64) (hE : F.cE = 0#64)
    (hf : AreaFree F.ws) : FarOK m m ids false cs F (turnFars ids) := by
  have hk : ∀ {a : Array Handle} {r : IdRen} {cells : List (BitVec 32)} {n cap : Nat}, KindOK a r cells n cap false → ∀ i, n ≤ i → r.get i = none := by
    intro a r cells n cap h i hi
    obtain ⟨hr, hn⟩ := h.dense rfl
    rw [hr]; exact ite_eq_right (by lia)
  have h123 : ∀ {κ : Nat}, 1 ≤ κ → κ ≤ 3 → κ = 1 ∨ κ = 2 ∨ κ = 3 := fun a b => by lia
  have hslots := slots_free (cs := cs) hl hf
  have hnone : ∀ (s : Nat) (x : (Nat × Nat) × Nat), (slots (dec cs) F.ws).getD s none ≠ some x := by
    intro s x hs
    rw [hslots, List.getD_eq_getElem?_getD, List.getElem?_replicate] at hs
    split at hs <;> cases hs
  refine ⟨⟨.start fun i hi => hk h.nm i (Nat.le_trans (Nat.le_succ _) hi), .start fun i hi => hk h.lv i (Nat.le_trans (Nat.le_succ _) hi), .start fun i hi => hk h.ex i (Nat.le_trans (Nat.le_succ _) hi)⟩,
    fun _ => ⟨rfl, fun κ h1 h3 i hi => ?_, rfl⟩, (fun e => nomatch e), fun κ h1 h3 => ?_, fun κ h1 h3 => ?_, h.cap,
    ⟨e, 0, he, hl, hm, ⟨?_, ?_, fun s κ i v hs => absurd hs (hnone s _), fun κ i hi => ?_⟩, ?_⟩, fun s hs hb => absurd (hf s hs) hb⟩
  · rcases h123 h1 h3 with rfl | rfl | rfl
    · exact hk h.nm i hi
    · exact hk h.lv i hi
    · exact hk h.ex i hi
  · rw [turn_seen]
    rcases h123 h1 h3 with rfl | rfl | rfl
    · exact hN
    · exact hL
    · exact hE
  · rcases h123 h1 h3 with rfl | rfl | rfl
    · exact h.nm.le
    · exact h.lv.le
    · exact h.ex.le
  · rw [hslots]; exact .empty (Nat.two_pow_pos e)
  · rw [hslots, List.countP_replicate]; rfl
  · rw [turn_seen] at hi; cases hi
  · rcases hr with hr | rfl
    · exact .inl hr
    · exact .inr ⟨rfl, rfl, fun e => nomatch e⟩

/-- **Behind a stream without a gap**: the two renumberings are one, the counters 0, no slot taken. -/
theorem farOK_end {m r : RenMap} {ids : IdImg} {cs : Chunks} {F : FarImg} {fs : Fars} (h : FarOK m r ids false cs F fs) :
    m = r ∧ F.cN = 0#64 ∧ F.cL = 0#64 ∧ F.cE = 0#64 ∧ AreaFree F.ws := by
  obtain ⟨hmr, -, hfs⟩ := h.off rfl
  have hc : ∀ κ, 1 ≤ κ → κ ≤ 3 → F.count κ = 0#64 := fun κ h1 h3 => by rw [h.count κ h1 h3, hfs, turn_seen]; rfl
  refine ⟨hmr, hc 1 (by lia) (by lia), hc 2 (by lia) (by lia), hc 3 (by lia) (by lia), fun s hs => ?_⟩
  obtain ⟨e, n, -, hl, -, hk, -⟩ := h.size
  apply dec_none.mp
  rw [← slots_getD (dec := dec cs) hs]
  cases hx : (slots (dec cs) F.ws).getD s none with
  | none => rfl
  | some x =>
    obtain ⟨⟨κ, i⟩, v⟩ := x
    have := (hk.sound s κ i v hx).1
    rw [hfs, turn_seen] at this; cases this

/-- Free words behind free words. -/
theorem AreaFree.append {a b : List (BitVec 64)} {N : Nat} (hl : a.length = 2 * N) (ha : AreaFree a) (hb : AreaFree b) : AreaFree (a ++ b) := by
  intro s hs
  rw [List.length_append] at hs
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge (2 * s + 1) a.length with h | h
  · rw [List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]; exact ha s h
  · rw [List.getElem?_append_right h, ← List.getD_eq_getElem?_getD, show 2 * s + 1 - a.length = 2 * (s - N) + 1 by lia]
    exact hb _ (by lia)

theorem AreaFree.take {ws : List (BitVec 64)} (N : Nat) (h : AreaFree ws) : AreaFree (ws.take (2 * N)) := by
  intro s hs
  rw [List.length_take] at hs
  rw [getD_take (by lia)]; exact h s (by lia)

theorem AreaFree.drop {ws : List (BitVec 64)} (N : Nat) (h : AreaFree ws) : AreaFree (ws.drop (2 * N)) := by
  intro s hs
  rw [List.length_drop] at hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, show 2 * N + (2 * s + 1) = 2 * (N + s) + 1 by lia]
  exact h _ (by lia)

/-- The room that `fr_parse` writes. -/
theorem room_ok {e : Nat} (he : e ≤ 28) (h : 10 ≤ e ∨ e = 0) :
    (BitVec.ofNat 64 (2 ^ e) - BitVec.ofNat 64 (2 ^ e - 1) >>> 3).toNat < 2 ^ e ∨ e = 0 := by
  rcases h with h | h
  · refine .inl ?_
    have h1 : 2 ^ 10 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) h
    have h2 : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) he
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    generalize 2 ^ e = N at h1 h2 ⊢
    rw [Nat.mod_eq_of_lt (show N - 1 < 2 ^ 64 by lia), Nat.mod_eq_of_lt (show N < 2 ^ 64 by lia)]
    have hq : 1 ≤ (N - 1) / 2 ^ 3 ∧ (N - 1) / 2 ^ 3 ≤ N := by lia
    generalize (N - 1) / 2 ^ 3 = q at hq ⊢
    rw [show 2 ^ 64 - q + N = N - q + 2 ^ 64 by lia, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
    lia
  · exact .inr h

/-! ## The cells -/

/-- The first word of a region. -/
theorem first_word {m : DataMem} {a a' : BitVec 64} {n : Nat} {F : SepProp} (h : m ⊨ memRegion a (8 + n) ∗ F) (hn : 8 + n ≤ 2 ^ 64) (ha : a' = a + 8#64) :
    ∃ v : BitVec 64, m ⊨ memRegion a' n ∗ ((a ↦₆₄ v) ∗ F) := by
  rw [memRegion_split a 8 n hn, memRegion_eight, sepConj_assoc, sepExists_sepConj_left] at h
  obtain ⟨hh, ⟨v, hv⟩, hk⟩ := h
  refine ⟨v, ?_⟩
  rw [ha, sepConj_left_comm]
  exact ⟨hh, hv, hk⟩

/-- Three words of a region of 24 bytes. -/
theorem three_words {m : DataMem} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 24 ∗ F) :
    ∃ u v w : BitVec 64, m ⊨ (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ v) ∗ ((a + 16#64) ↦₆₄ w) ∗ F := by
  obtain ⟨u, h⟩ := first_word (n := 16) h (by lia) (a' := a + 8#64) rfl
  obtain ⟨v, h⟩ := first_word (n := 8) h (by lia) (a' := a + 16#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨w, h⟩ := first_word (n := 0) h (by lia) (a' := a + 24#64) (by rw [BitVec.add_assoc]; rfl)
  refine ⟨u, v, w, Satisfies.mono (Entails.of_eq ?_) h⟩
  rw [memRegion_zero, emp_sepConj]; ac_rfl

/-- The area cut behind `N` slots. -/
theorem area_cut (far : BitVec 64) {ws : List (BitVec 64)} {N : Nat} (h : 2 * N ≤ ws.length) :
    (far ↦₆₄* ws) = (far ↦₆₄* ws.take (2 * N)) ∗ ((far + BitVec.ofNat 64 (16 * N)) ↦₆₄* ws.drop (2 * N)) := by
  conv => lhs; rw [← List.take_append_drop (2 * N) ws]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left h, show 8 * (2 * N) = 16 * N by lia]

/-- **The area opened** at a stream's start: the list's words with some values, the counters 0, the area cut behind `N` slots. -/
theorem area_open {m : DataMem} {S far : BitVec 64} {ws : List (BitVec 64)} {F : SepProp} {N : Nat} (hN : 2 * N ≤ ws.length)
    (h : m ⊨ AreaCells S far (0#64, 0#64, 0#64) ws ∗ F) :
    ∃ G : FarImg, G.cN = 0#64 ∧ G.cL = 0#64 ∧ G.cE = 0#64 ∧
      m ⊨ G.words S ∗ (far ↦₆₄* ws.take (2 * N)) ∗ ((far + BitVec.ofNat 64 (16 * N)) ↦₆₄* ws.drop (2 * N)) ∗ F := by
  unfold AreaCells at h
  rw [area_cut far hN] at h
  obtain ⟨u, v, w, h⟩ := three_words (Satisfies.mono (Entails.of_eq (by
    show _ = memRegion (S + 3720#64) 24 ∗ (memRegion (S + 3776#64) 24 ∗ ((S + 3800#64) ↦₆₄ 0#64) ∗ ((S + 3808#64) ↦₆₄ 0#64) ∗ ((S + 3816#64) ↦₆₄ 0#64) ∗
      (far ↦₆₄* ws.take (2 * N)) ∗ ((far + BitVec.ofNat 64 (16 * N)) ↦₆₄* ws.drop (2 * N)) ∗ F)
    ac_rfl)) h)
  obtain ⟨b1, b2, b3, h⟩ := three_words (Satisfies.mono (Entails.of_eq (by
    show _ = memRegion (S + 3776#64) 24 ∗ (((S + 3720#64) ↦₆₄ u) ∗ ((S + 3720#64 + 8#64) ↦₆₄ v) ∗ ((S + 3720#64 + 16#64) ↦₆₄ w) ∗ ((S + 3800#64) ↦₆₄ 0#64) ∗ ((S + 3808#64) ↦₆₄ 0#64) ∗
      ((S + 3816#64) ↦₆₄ 0#64) ∗ (far ↦₆₄* ws.take (2 * N)) ∗ ((far + BitVec.ofNat 64 (16 * N)) ↦₆₄* ws.drop (2 * N)) ∗ F)
    ac_rfl)) h)
  refine ⟨⟨u, v, w, b1, b2, b3, 0#64, 0#64, 0#64, []⟩, rfl, rfl, rfl, ?_⟩
  unfold FarImg.words
  rw [show S + 3728#64 = S + 3720#64 + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3736#64 = S + 3720#64 + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3784#64 = S + 3776#64 + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show S + 3792#64 = S + 3776#64 + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  exact Satisfies.mono (Entails.of_eq (by ac_rfl)) h

/-- Three cells are a region of 24 bytes. -/
theorem three_region (a u v w : BitVec 64) : (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ v) ∗ ((a + 16#64) ↦₆₄ w) ⊢ memRegion a 24 := by
  have h1 := memRegion_split a 8 16 (by lia)
  have h2 := memRegion_split (a + BitVec.ofNat 64 8) 8 8 (by lia)
  rw [show a + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = a + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))

/-- **The area closed** at a stream's end: the list's cells and the rest behind them. -/
theorem area_close {S far : BitVec 64} {G : FarImg} {rest : List (BitVec 64)} {N : Nat} (hb : G.base = far) (hl : G.ws.length = 2 * N) :
    FarCells S G ∗ ((far + BitVec.ofNat 64 (16 * N)) ↦₆₄* rest) ⊢ AreaCells S far (G.cN, G.cL, G.cE) (G.ws ++ rest) := by
  unfold FarCells FarImg.words AreaCells
  rw [area_cut (N := N) far (by rw [List.length_append]; lia), List.take_append_of_le_length (by lia), List.take_of_length_le (by lia), List.drop_append_of_le_length (by lia),
    List.drop_of_length_le (by lia), List.nil_append, hb]
  have h1 := three_region (S + 3720#64) G.mask G.room far
  have h2 := three_region (S + 3776#64) G.bN G.bL G.bE
  rw [show S + 3720#64 + 8#64 = S + 3728#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3720#64 + 16#64 = S + 3736#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show S + 3776#64 + 8#64 = S + 3784#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3776#64 + 16#64 = S + 3792#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono h1 (sepConj_mono_left h2))
  ac_rfl

end ConLecheX86.F2.Prove.F1.Gap
