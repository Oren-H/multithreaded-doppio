import ConLecheX86.Prove.F11.Iota.PartsOfForms
import ConLecheX86.Prove.F11.G4.P2Lemmas
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

theorem round8_two (n : Nat) : round8 (4 * (n + 2)) = round8 (4 * n) + 8 := by unfold round8; lia

theorem round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; lia

theorem round8_mod (n : Nat) : round8 n % 8 = 0 := by unfold round8; lia

theorem segU32_lo (ws : List (BitVec 64)) (k : Nat) (hk : k % 2 = 0) :
    segU32 ws k = ((ws.getD (k / 2) 0#64).extractLsb' 0 32).toNat := by
  unfold segU32
  rw [hk, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.extractLsb'_toNat]
  simp

theorem segU32_hi (ws : List (BitVec 64)) (k : Nat) (hk : k % 2 = 1) :
    segU32 ws k = ((ws.getD (k / 2) 0#64).extractLsb' 32 32).toNat := by
  unfold segU32
  rw [hk, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

theorem segU32_cons2 (w : BitVec 64) (ws : List (BitVec 64)) (j : Nat) :
    segU32 (w :: ws) (j + 2) = segU32 ws j := by
  unfold segU32
  rw [show (j + 2) / 2 = j / 2 + 1 by lia, show (j + 2) % 2 = j % 2 by lia, List.getD_cons_succ]

theorem segU32_append (A B : List (BitVec 64)) (j : Nat) :
    segU32 (A ++ B) (2 * A.length + j) = segU32 B j := by
  induction A with
  | nil => simp
  | cons w A ih =>
    rw [List.cons_append, List.length_cons, show 2 * (A.length + 1) + j = (2 * A.length + j) + 2 by lia,
      segU32_cons2, ih]

theorem segU32_two (v1 v2 : BitVec 32) (ws : List (BitVec 64)) :
    segU32 ((v2 ++ v1) :: ws) 0 = v1.toNat ∧ segU32 ((v2 ++ v1) :: ws) 1 = v2.toNat := by
  refine ⟨?_, ?_⟩
  · rw [segU32_lo _ 0 rfl, show (0 : Nat) / 2 = 0 from rfl, List.getD_cons_zero,
      BitVec.extractLsb'_append_eq_right]
  · rw [segU32_hi _ 1 rfl, show (1 : Nat) / 2 = 0 from rfl, List.getD_cons_zero,
      BitVec.extractLsb'_append_eq_left]

theorem halves_word (a : BitVec 64) (v1 v2 : BitVec 32) :
    ((a ↦₃₂ v1) ∗ ((a + 4#64) ↦₃₂ v2)) = (a ↦₆₄ (v2 ++ v1)) := by
  rw [pointsTo64_halves, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

/-- **A W_IB list with its pad is words**: `n` u32 cells at `a` and the `round8 (4 n) - 4 n` bytes after them are
`round8 (4 n) / 8` words at `a` whose u32 cells are the list's. -/
theorem cells_words : ∀ (vs : List (BitVec 32)) (a : BitVec 64),
    ((a ↦₃₂* vs) ∗ memRegion (a + BitVec.ofNat 64 (4 * vs.length)) (round8 (4 * vs.length) - 4 * vs.length)) ⊢
      ∃∗ ws : List (BitVec 64), ⌜ws.length = round8 (4 * vs.length) / 8 ∧
        ∀ j (hj : j < vs.length), segU32 ws j = vs[j].toNat⌝ ∗ (a ↦₆₄* ws)
  | [], a => by
    have e : round8 (4 * ([] : List (BitVec 32)).length) - 4 * ([] : List (BitVec 32)).length = 0 := by
      simp [round8]
    rw [e, memRegion_zero, pointsToWords32_nil, sepConj_emp]
    refine Entails.sepExists_right [] ?_
    rw [pointsToWords64_nil]
    exact Entails.pure_right ⟨by simp [round8], fun j hj => absurd hj (by simp)⟩ (entails_refl _)
  | [v], a => by
    have e1 : round8 (4 * [v].length) - 4 * [v].length = 4 := by simp [round8]
    have e2 : a + BitVec.ofNat 64 (4 * [v].length) = a + 4#64 := rfl
    rw [e1, e2, ConLecheX86.Prove.F11.G4.P2.memRegion_four, pointsToWords32_cons, pointsToWords32_nil, sepConj_emp,
      sepConj_sepExists]
    refine sepExists_elim fun u => Entails.sepExists_right [u ++ v] ?_
    rw [halves_word, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    refine Entails.pure_right ⟨by simp [round8], fun j hj => ?_⟩ (entails_refl _)
    obtain rfl : j = 0 := by simpa using hj
    exact (segU32_two v u []).1
  | v1 :: v2 :: vs, a => by
    have ih := cells_words vs (a + 8#64)
    have e1 : round8 (4 * (v1 :: v2 :: vs).length) - 4 * (v1 :: v2 :: vs).length =
        round8 (4 * vs.length) - 4 * vs.length := by
      simp only [List.length_cons]; rw [round8_two]; lia
    have e2 : a + BitVec.ofNat 64 (4 * (v1 :: v2 :: vs).length) = a + 8#64 + BitVec.ofNat 64 (4 * vs.length) := by
      simp only [List.length_cons]
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 (4 * (vs.length + 1 + 1)) = BitVec.ofNat 64 8 + BitVec.ofNat 64 (4 * vs.length)
      rw [BitVec.ofNat_add_ofNat]; congr 1; lia
    have e3 : a + 4#64 + 4#64 = a + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2, pointsToWords32_cons, pointsToWords32_cons, e3, ← sepConj_assoc, halves_word, sepConj_assoc]
    refine entails_trans (sepConj_mono_right ih) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => Entails.sepExists_right ((v2 ++ v1) :: ws) ?_
    rw [sepConj_pure_left_comm]
    refine Entails.pure_left fun ⟨hl, hc⟩ => Entails.pure_right ⟨?_, ?_⟩ ?_
    · simp only [List.length_cons] at hl ⊢; rw [hl, round8_two]
      have := round8_mod (4 * vs.length); lia
    · intro j hj
      match j, hj with
      | 0, _ => exact (segU32_two v1 v2 ws).1
      | 1, _ => exact (segU32_two v1 v2 ws).2
      | j + 2, hj =>
        rw [segU32_cons2]
        simp only [List.length_cons] at hj
        exact hc j (by lia)
    · rw [pointsToWords64_cons]; exact entails_refl _

/-- The address `W + c * 4` of the `i`-th u32 cell of a list at `M` (no wrap), relative to the segment's base. -/
theorem ea_idx4 {W c b : BitVec 64} {M i : Nat} (hW : W.toNat = M) (hc : c.toNat = i) (hb : b.toNat ≤ M)
    (hlt : M + 4 * i < 2 ^ 64) : (W + c * 4#64 - b).toNat = M + 4 * i - b.toNat := by
  have e : (W + c * 4#64).toNat = M + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hW, hc, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i * 4) (by lia)]
    lia
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; lia), e]

/-- A 32-bit load at a 4-aligned offset `off = 4 k` of a word list is the u32
cell `segU32 ws k`. -/
theorem rd32_eq {ws : List (BitVec 64)} {off k v : Nat} (ho : off = 4 * k) (hv : segU32 ws k = v) :
    ((ws.getD (off / 8) 0#64 >>> (8 * (off % 8))).setWidth 32) = BitVec.ofNat 32 v := by
  subst ho hv
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, segU32, show 4 * k / 8 = k / 2 by lia,
    show 8 * (4 * k % 8) = 32 * (k % 2) by lia, Nat.mod_mod]

theorem sw64_ofNat32 {q : Nat} (h : q < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 q) = BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia

theorem segU32_lt (ws : List (BitVec 64)) (k : Nat) : segU32 ws k < 2 ^ 32 := Nat.mod_lt _ (by decide)

end ConLecheX86.Prove.F11.Iota.PartsOf
