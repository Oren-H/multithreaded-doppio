import ConLecheX86.F2.Prove.F11.Iota.Contracts
import X86WP.Heap.Words
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F11 (IbList round8)
open ConLecheX86.Prove.F11.G4.P2 (memRegion_four)

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfMotW
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11.Iota

/-- Pairs of u32 cells as words, the first of each pair the low half. -/
def pairs : List (BitVec 32) → List (BitVec 64)
  | a :: b :: r => (b ++ a) :: pairs r
  | _ => []

theorem pairs_length : ∀ D : List (BitVec 32), D.length % 2 = 0 → (pairs D).length = D.length / 2
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: r, h => by
    simp only [pairs, List.length_cons] at h ⊢
    rw [pairs_length r (by lia)]; lia

theorem ext_lo (a b : BitVec 32) : (b ++ a).extractLsb' 0 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt; lia

theorem ext_hi (a b : BitVec 32) : (b ++ a).extractLsb' 32 32 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt; lia

theorem ibList_pairs : ∀ (L : BitVec 64) (D : List (BitVec 32)), D.length % 2 = 0 →
    IbList L D = (L ↦₆₄* pairs D)
  | _, [], _ => rfl
  | _, [_], h => by simp at h
  | L, a :: b :: r, h => by
    have ih := ibList_pairs (L + 8#64) r (by simp only [List.length_cons] at h; lia)
    show ((L ↦₃₂ a) ∗ (((L + 4#64) ↦₃₂ b) ∗ IbList (L + 4#64 + 4#64) r)) =
      ((L ↦₆₄ (b ++ a)) ∗ ((L + 8#64) ↦₆₄* pairs r))
    rw [pointsTo64_halves, ext_lo, ext_hi, show L + 4#64 + 4#64 = L + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ih, sepConj_assoc]

/-- The u32 cells of the pairs are the cells. -/
theorem segU32_pairs : ∀ (D : List (BitVec 32)) (j : Nat), D.length % 2 = 0 → (hj : j < D.length) →
    segU32 (pairs D) j = (D[j]).toNat
  | [], _, _, h => by simp at h
  | [_], _, h, _ => by simp at h
  | a :: b :: r, 0, _, _ => by
    show (((b ++ a) :: pairs r).getD 0 0#64 >>> (32 * 0)).toNat % 2 ^ 32 = a.toNat
    rw [List.getD_cons_zero, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_append_eq_mul_add]
    have := a.isLt; have := b.isLt; lia
  | a :: b :: r, 1, _, _ => by
    show (((b ++ a) :: pairs r).getD 0 0#64 >>> (32 * 1)).toNat % 2 ^ 32 = b.toNat
    rw [List.getD_cons_zero, BitVec.toNat_ushiftRight, BitVec.toNat_append_eq_mul_add,
      Nat.shiftRight_eq_div_pow]
    have := a.isLt; have := b.isLt
    rw [show 32 * 1 = 32 from rfl]
    lia
  | a :: b :: r, j + 2, h, hj => by
    have ih := segU32_pairs r j (by simp only [List.length_cons] at h; lia)
      (by simp only [List.length_cons] at hj; lia)
    simp only [List.getElem_cons_succ]
    rw [← ih]
    simp only [segU32, pairs]
    rw [show (j + 2) / 2 = j / 2 + 1 by lia, show (j + 2) % 2 = j % 2 by lia, List.getD_cons_succ]

/-- **A u32 list with its pad to a word is words**: the list `vs` at `L`, then the `round8 (4 |vs|) - 4 |vs|`
pad bytes (none or four), are `round8 (4 |vs|) / 8` words whose u32 cells start with `vs`. -/
theorem pad_words (L : BitVec 64) (vs : List (BitVec 32)) (n : Nat) (hn : vs.length = n) :
    (IbList L vs ∗ memRegion (L + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n)) ⊢
      ∃∗ ws : List (BitVec 64), ⌜8 * ws.length = round8 (4 * n) ∧
        ∀ j (hj : j < vs.length), segU32 ws j = (vs[j]).toNat⌝ ∗ (L ↦₆₄* ws) := by
  subst hn
  rcases Nat.mod_two_eq_zero_or_one vs.length with he | ho
  ·
    have hr : round8 (4 * vs.length) - 4 * vs.length = 0 := by unfold round8; lia
    rw [hr, memRegion_zero, sepConj_emp, ibList_pairs L vs he]
    refine Entails.sepExists_right (pairs vs) (pure_intro ⟨?_, fun j hj => segU32_pairs vs j he hj⟩)
    rw [pairs_length vs he]; unfold round8; lia
  ·
    have hr : round8 (4 * vs.length) - 4 * vs.length = 4 := by unfold round8; lia
    rw [hr, memRegion_four, sepExists_sepConj_right]
    refine Entails.sepExists_elim fun v => ?_
    have he' : (vs ++ [v]).length % 2 = 0 := by simp only [List.length_append, List.length_singleton]; lia
    have hjoin : (IbList L vs ∗ ((L + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v)) = IbList L (vs ++ [v]) := by
      show _ = X86WP.Heap.pointsToWords32 L (vs ++ [v])
      rw [X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    rw [hjoin, ibList_pairs L (vs ++ [v]) he']
    refine Entails.sepExists_right (pairs (vs ++ [v])) (pure_intro ⟨?_, fun j hj => ?_⟩)
    · rw [pairs_length _ he']; simp only [List.length_append, List.length_singleton]; unfold round8; lia
    · rw [segU32_pairs _ j he' (by simp only [List.length_append, List.length_singleton]; lia),
        List.getElem_append_left hj]

/-- `pad_words` for a list of handles written as u32 cells (`u32s`): the cells read back as the handles mod
`2 ^ 32`. -/
theorem pad_words_hs (L : BitVec 64) (hs : List Nat) :
    (IbList L (hs.map (BitVec.ofNat 32)) ∗
      memRegion (L + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length)) ⊢
      ∃∗ ws : List (BitVec 64), ⌜8 * ws.length = round8 (4 * hs.length) ∧
        ∀ j (hj : j < hs.length), segU32 ws j = hs[j] % 2 ^ 32⌝ ∗ (L ↦₆₄* ws) := by
  refine entails_trans (pad_words L (hs.map (BitVec.ofNat 32)) hs.length (List.length_map _)) ?_
  refine Entails.sepExists_elim fun ws => Entails.sepExists_right ws ?_
  refine pure_elim fun ⟨h1, h2⟩ => pure_intro ⟨h1, fun j hj => ?_⟩
  have := h2 j (by rw [List.length_map]; exact hj)
  rw [this, List.getElem_map, BitVec.toNat_ofNat]

theorem memRegion_words32 : ∀ (k : Nat) (a : BitVec 64), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ IbList a ws
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (pure_intro rfl)
  | k + 1, a, hk => by
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four]
    refine entails_trans (sepConj_mono_right (memRegion_words32 k _ (by lia))) ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun ws => ?_
    refine Entails.sepExists_right (v :: ws) ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun hl => ?_
    show _ ⊢ ⌜(v :: ws).length = k + 1⌝ ∗ X86WP.Heap.pointsToWords32 a (v :: ws)
    rw [Heap.pointsToWords32_cons]
    exact pure_intro (by simp [hl])

/-- `segU32` past a prefix of words: the cells of the second list, `2 |ws1|` cells on. -/
theorem segU32_append_right (ws1 ws2 : List (BitVec 64)) (j : Nat) :
    segU32 (ws1 ++ ws2) (2 * ws1.length + j) = segU32 ws2 j := by
  simp only [segU32]
  rw [show (2 * ws1.length + j) / 2 = ws1.length + j / 2 by lia,
    show (2 * ws1.length + j) % 2 = j % 2 by lia]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- `segW` inside a prefix of words. -/
theorem segW_append_left {base : BitVec 64} {ws1 : List (BitVec 64)} (ws2 : List (BitVec 64)) {i : Nat}
    (hi : i < ws1.length) :
    segW base (ws1 ++ ws2) (base.toNat + 8 * i) = (ws1.getD i 0#64).toNat := by
  simp only [segW]
  rw [show (base.toNat + 8 * i - base.toNat) / 8 = i by lia]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Words are bytes (the same statement and proof as `Iota.BlockReadsCuts.words_region`). -/
theorem words_region : ∀ (a : BitVec 64) (ws : List (BitVec 64)), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | a, w :: ws, h => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia,
      memRegion_split a 8 _ (by simp only [List.length_cons] at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words_region _ ws (by simp only [List.length_cons] at h; lia))

theorem mr_at (b : BitVec 64) (o i j n o' : Nat) (hn : i + j = n) (ho : o + i = o') (h : n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 o) n =
      memRegion (b + BitVec.ofNat 64 o) i ∗ memRegion (b + BitVec.ofNat 64 o') j := by
  subst hn ho
  rw [memRegion_split _ i j h, BitVec.add_assoc, BitVec.ofNat_add]

/-- The seven words of the `IotaRec` record as regions (as `RecOfEntry.rec56`, the same text). -/
theorem rec56 (b : BitVec 64) : memRegion b 56 =
    memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗
      memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 := by
  rw [show memRegion b 56 = memRegion b (8 + 48) from rfl, memRegion_split b 8 48 (by decide),
    mr_at b 8 8 40 48 16 rfl rfl (by decide), mr_at b 16 8 32 40 24 rfl rfl (by decide),
    mr_at b 24 8 24 32 32 rfl rfl (by decide), mr_at b 32 8 16 24 40 rfl rfl (by decide),
    mr_at b 40 8 8 16 48 rfl rfl (by decide)]

/-- `segU32` of an append, inside the first part. -/
theorem segU32_append_left (ws1 ws2 : List (BitVec 64)) {j : Nat} (hj : j < 2 * ws1.length) :
    segU32 (ws1 ++ ws2) j = segU32 ws1 j := by
  simp only [segU32]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j / 2 < ws1.length by lia)]

theorem rec7_words (b w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗
      ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6)) =
      (b ↦₆₄* [w0, w1, w2, w3, w4, w5, w6]) := by
  have e2 : b + 8#64 + 8#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 16#64 + 8#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 24#64 + 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 32#64 + 8#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 40#64 + 8#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, e2, e3, e4, e5, e6]

theorem join5 {b a1 a2 a3 a4 : BitVec 64} {r ws1 ws2 ws3 ws4 : List (BitVec 64)}
    (h1 : a1.toNat = b.toNat + 8 * r.length) (h2 : a2.toNat = a1.toNat + 8 * ws1.length)
    (h3 : a3.toNat = a2.toNat + 8 * ws2.length) (h4 : a4.toNat = a3.toNat + 8 * ws3.length) :
    ((b ↦₆₄* r) ∗ (a1 ↦₆₄* ws1) ∗ (a2 ↦₆₄* ws2) ∗ (a3 ↦₆₄* ws3) ∗ (a4 ↦₆₄* ws4)) =
      (b ↦₆₄* (r ++ ws1 ++ ws2 ++ ws3 ++ ws4)) := by
  have hl1 := a1.isLt; have hl2 := a2.isLt; have hl3 := a3.isLt; have hl4 := a4.isLt
  have e1 : b + BitVec.ofNat 64 (8 * r.length) = a1 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e2 : b + BitVec.ofNat 64 (8 * (r ++ ws1).length) = a2 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [List.length_append]; lia
  have e3 : b + BitVec.ofNat 64 (8 * (r ++ ws1 ++ ws2).length) = a3 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [List.length_append]; lia
  have e4 : b + BitVec.ofNat 64 (8 * (r ++ ws1 ++ ws2 ++ ws3).length) = a4 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [List.length_append]; lia
  rw [WordList.words_append, WordList.words_append, WordList.words_append, WordList.words_append,
    e1, e2, e3, e4]
  simp only [sepConj_assoc]

end ConLecheX86.F2.Prove.F11.Iota.RecOfMotW
