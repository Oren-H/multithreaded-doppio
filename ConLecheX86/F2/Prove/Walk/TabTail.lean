import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Models.Head.Force

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-- The last `n` places of `xs` and of `ys` hold the same: `xs` read from `n`, `ys` from `n'` downwards. -/
def SameTail (xs ys : Array Handle) (n n' : Nat) : Prop := n ≤ xs.size ∧ n' ≤ ys.size ∧ n ≤ n' ∧ ∀ j, j < n → xs[n - 1 - j]? = ys[n' - 1 - j]?

/-- **The walk over two arrays that agree at their ends is one walk.** -/
theorem revGo_tail {xs ys : Array Handle} {n n' : Nat} (hs : SameTail xs ys n n') : ∀ k, k ≤ n → ∀ (h : Handle) (d : Nat) (s : WS),
    instRevGoF2 memoNever ys n' k h d s = instRevGoF2 memoNever xs n k h d s := by
  obtain ⟨hx, hy, hnn, hsame⟩ := hs
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hkn h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s
  have henter : ∀ {c : Handle}, c < h → ∀ (d : Nat) (s : WS), instRevEnterF2 memoNever ys n' k c d s = instRevEnterF2 memoNever xs n k c d s := by
    intro c hc d s
    rw [instRevEnterF2, instRevEnterF2, ihh c hc d s]
  rw [instRevGoF2, instRevGoF2]
  cases hv : s.st.viewE? h with
  | none => rfl
  | some v =>
    cases v with
    | bvar i =>
      dsimp only
      by_cases hb : i < d
      · rw [ite_eq_left hb, ite_eq_left hb]
      rw [ite_eq_right hb, ite_eq_right hb]
      by_cases hj : i - d < k
      · have h1 : i - d < n' ∧ n' ≤ ys.size := ⟨by omega, hy⟩
        have h2 : i - d < n ∧ n ≤ xs.size := ⟨by omega, hx⟩
        rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left h1, dite_eq_left h2]
        have hw : ys[n' - 1 - (i - d)]'(by omega) = xs[n - 1 - (i - d)]'(by omega) := by
          have := hsame (i - d) (by omega)
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at this
          exact (Option.some.inj this).symm
        simp only [hw, ihk (i - d) hj (by omega)]
      · rw [dite_eq_right hj, dite_eq_right hj]
    | app f a =>
      dsimp only
      by_cases hf : f < h
      · by_cases ha : a < h
        · simp only [dite_eq_left hf, dite_eq_left ha, withMemo_never, henter hf, henter ha]
        · simp only [dite_eq_left hf, dite_eq_right ha]
      · simp only [dite_eq_right hf]
    | lam ty b =>
      dsimp only
      by_cases hf : ty < h
      · by_cases ha : b < h
        · simp only [dite_eq_left hf, dite_eq_left ha, withMemo_never, henter hf, henter ha]
        · simp only [dite_eq_left hf, dite_eq_right ha]
      · simp only [dite_eq_right hf]
    | forallE ty b =>
      dsimp only
      by_cases hf : ty < h
      · by_cases ha : b < h
        · simp only [dite_eq_left hf, dite_eq_left ha, withMemo_never, henter hf, henter ha]
        · simp only [dite_eq_left hf, dite_eq_right ha]
      · simp only [dite_eq_right hf]
    | letE ty x b =>
      dsimp only
      by_cases hf : ty < h
      · by_cases hx' : x < h
        · by_cases ha : b < h
          · simp only [dite_eq_left hf, dite_eq_left hx', dite_eq_left ha, withMemo_never, henter hf, henter hx', henter ha]
          · simp only [dite_eq_left hf, dite_eq_left hx', dite_eq_right ha]
        · simp only [dite_eq_left hf, dite_eq_right hx']
      · simp only [dite_eq_right hf]
    | proj sn i e =>
      dsimp only
      by_cases hf : e < h
      · simp only [dite_eq_left hf, withMemo_never, henter hf]
      · simp only [dite_eq_right hf]
    | _ => rfl

/-- **The live slots of a walk over `n` arguments are true for a longer array with the same end.** -/
theorem memoInv_tail {xs ys : Array Handle} {n n' : Nat} (hs : SameTail xs ys n n') (hlt : n' < 2 ^ 16) {st : Store} {g : BitVec 32} {ws : List (BitVec 64)}
    (h : MemoInv Rest.none xs n st g ws) : MemoInv Rest.none ys n' st g ws := by
  intro i hi hg e d k hkey he hd hk
  have hk' : KOK n k := ⟨hk.1, .inl (by rcases hk.2 with h | h <;> omega)⟩
  obtain ⟨E, hE, h2⟩ := h i hi hg e d k hkey he hd hk'
  refine ⟨E, hE, ?_⟩
  simp only [Rest.other_none, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
  obtain ⟨h3, h4, h5, h6⟩ := h2
  refine ⟨h3, h4, Nat.le_trans h5 hs.2.2.1, ?_⟩
  unfold StableAt at h6 ⊢
  rw [revGo_tail hs k h5]; exact h6

/-- Values put in front of an array: its end stays. -/
theorem SameTail.append (lows xs : Array Handle) {n : Nat} (hn : n ≤ xs.size) (h : n = xs.size) : SameTail xs (lows ++ xs) n (lows.size + n) := by
  subst h
  refine ⟨hn, by simp, by omega, fun j hj => ?_⟩
  rw [Array.getElem?_append_right (by omega)]
  congr 1; omega

/-- The values nearest to a top: `n` of them are the end of `n'` of them. -/
theorem SameTail.hsBelow (A : ConLecheX86.Link.Head.Area) {e n n' : Nat} (hn : n ≤ n') (he : n' ≤ e) : SameTail (A.hsBelow e n) (A.hsBelow e n') n n' := by
  refine ⟨by simp [ConLecheX86.Link.Head.Area.hsBelow], by simp [ConLecheX86.Link.Head.Area.hsBelow], hn, fun j hj => ?_⟩
  simp only [ConLecheX86.Link.Head.Area.hsBelow, List.getElem?_toArray, List.getElem?_map]
  rw [List.getElem?_range (by omega), List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.some.injEq]
  congr 1; omega

/-- **The table's slots, true for the values nearest to a top, are true for more of them.** -/
theorem memoInv_hsBelow (A : ConLecheX86.Link.Head.Area) {e n n' : Nat} (hn : n ≤ n') (he : n' ≤ e) (hlt : n' < 2 ^ 16) {st : Store} {g : BitVec 32} {ws : List (BitVec 64)}
    (h : MemoInv Rest.none (A.hsBelow e n) n st g ws) : MemoInv Rest.none (A.hsBelow e n') n' st g ws := memoInv_tail (.hsBelow A hn he) hlt h

end ConLecheX86.F2.Prove.Walk
