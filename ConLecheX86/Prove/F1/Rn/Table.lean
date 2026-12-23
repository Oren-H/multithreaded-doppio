import ConLecheX86.M5.Renum
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open ConLecheX86.Model.Renum

namespace ConLecheX86.Prove.F1.Rn

/-- The number of words of one table. -/
def tabLen : Nat := 1048576

/-- The address of the table of kind `k` (1 names, 2 levels, 3 expressions). -/
def tabAt (S : BitVec 64) (k : Nat) : BitVec 64 := S + BitVec.ofNat 64 (54525952 + (k - 1) * 4194304)

/-- The table `T` stands for the renumbering `m`. -/
structure TabOK (m : IdRen) (T : List (BitVec 32)) : Prop where
  len : T.length = tabLen
  next : m.next ≤ tabLen + 1
  lt : ∀ i k, m.get i = some k → k < m.next
  cell : ∀ i, i < tabLen → (T.getD i 0#32).toNat = (match m.get i with | none => 0 | some k => k + 1)
  out : ∀ i, tabLen ≤ i → m.get i = none

/-- The word that replaces the used number `v`: the table's word less one, or all ones where the table does not reach. -/
def wordOf (T : List (BitVec 32)) (v : BitVec 64) : BitVec 64 :=
  if v.toNat < tabLen then BitVec.setWidth 64 (T.getD v.toNat 0#32) - 1#64 else 18446744073709551615#64

/-- **The replaced word is the renumbering's word.** -/
theorem TabOK.word {m : IdRen} {T : List (BitVec 32)} (h : TabOK m T) (v : BitVec 64) :
    (wordOf T v).toNat = m.word v.toNat := by
  unfold wordOf IdRen.word
  by_cases hv : v.toNat < tabLen
  · rw [ite_eq_left hv]
    have hc := h.cell v.toNat hv
    have hlt : (T.getD v.toNat 0#32).toNat < 2 ^ 32 := (T.getD v.toNat 0#32).isLt
    have hw : (BitVec.setWidth 64 (T.getD v.toNat 0#32)).toNat = (T.getD v.toNat 0#32).toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    cases hg : m.get v.toNat with
    | none =>
      rw [hg] at hc
      have h0 : BitVec.setWidth 64 (T.getD v.toNat 0#32) = 0#64 := BitVec.eq_of_toNat_eq (by rw [hw, hc]; rfl)
      rw [h0]; rfl
    | some k =>
      rw [hg] at hc
      dsimp only at hc
      have hk : k < tabLen + 1 := Nat.lt_of_lt_of_le (h.lt _ k hg) h.next
      unfold tabLen at hk
      rw [BitVec.toNat_sub, hw, hc]
      show (2 ^ 64 - 1 + (k + 1)) % 2 ^ 64 = k
      omega
  · rw [ite_eq_right hv, h.out v.toNat (Nat.le_of_not_lt hv)]; rfl

/-- **The table after the number `i` is bound** to the next dense number. -/
theorem TabOK.bind {m : IdRen} {T : List (BitVec 32)} (h : TabOK m T) {i : Nat} (hi : i < tabLen)
    (hn : m.next ≤ tabLen) {w : BitVec 32} (hw : w.toNat = m.next + 1) : TabOK (m.bind i) (T.set i w) := by
  refine ⟨by rw [List.length_set]; exact h.len, Nat.succ_le_succ hn, ?_, ?_, ?_⟩
  · intro j k
    unfold IdRen.bind
    dsimp only
    by_cases hj : j = i
    · rw [ite_eq_left hj]; intro e; cases e; exact Nat.lt_succ_self _
    · rw [ite_eq_right hj]; intro e; exact Nat.lt_succ_of_lt (h.lt j k e)
  · intro j hj
    unfold IdRen.bind
    dsimp only
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [h.len]; exact hi), Option.getD_some, hw]
    · rw [ite_eq_right hji, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji), ← List.getD_eq_getElem?_getD]
      exact h.cell j hj
  · intro j hj
    unfold IdRen.bind
    dsimp only
    rw [ite_eq_right (by omega)]
    exact h.out j hj

/-- A number is free exactly when its word is 0. -/
theorem TabOK.free_iff {m : IdRen} {T : List (BitVec 32)} (h : TabOK m T) {i : Nat} (hi : i < tabLen) :
    m.free i = true ↔ (T.getD i 0#32) = 0#32 := by
  have hc := h.cell i hi
  have hu : m.next ≠ unbound := by
    have := h.next
    unfold tabLen at this
    unfold unbound
    omega
  unfold IdRen.free
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, -⟩
    rw [Option.isNone_iff_eq_none.mp h1] at hc
    exact BitVec.eq_of_toNat_eq hc
  · intro h0
    rw [h0] at hc
    refine ⟨?_, hu⟩
    cases hg : m.get i with
    | none => rfl
    | some k => rw [hg] at hc; exact absurd hc.symm (Nat.succ_ne_zero k)

/-- A table of zeros. (Irreducible: no comparison may run through its million words.) -/
@[irreducible] def zeroTab : List (BitVec 32) := List.replicate tabLen 0#32

theorem zeroTab_length : zeroTab.length = tabLen := by unfold zeroTab; exact List.length_replicate

/-- A table of zeros stands for the renumbering in which nothing is bound. -/
theorem TabOK.zeros : TabOK (.dense 0) zeroTab := by
  refine ⟨zeroTab_length, Nat.zero_le _, ?_, ?_, ?_⟩
  · intro i k
    unfold IdRen.dense
    dsimp only
    rw [ite_eq_right (Nat.not_lt_zero i)]; intro e; cases e
  · intro i hi
    unfold IdRen.dense
    dsimp only
    unfold zeroTab
    rw [ite_eq_right (Nat.not_lt_zero i), List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]; rfl
  · intro i _
    unfold IdRen.dense
    dsimp only
    rw [ite_eq_right (Nat.not_lt_zero i)]

/-- With the number 0 bound to 0, the table stands for the start of the names and of the levels. -/
theorem TabOK.start : TabOK (.dense 1) (zeroTab.set 0 1#32) := by
  have h := TabOK.zeros.bind (i := 0) (of_decide_eq_true rfl) (Nat.zero_le _) (w := 1#32) rfl
  have e : (IdRen.dense 0).bind 0 = .dense 1 := by
    unfold IdRen.bind IdRen.dense
    congr 1
    funext j
    dsimp only
    by_cases hj : j = 0
    · subst hj; rfl
    · rw [ite_eq_right hj, ite_eq_right (Nat.not_lt_zero j), ite_eq_right (by omega)]
  rwa [e] at h

end ConLecheX86.Prove.F1.Rn
