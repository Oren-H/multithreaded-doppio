import ConLecheX86.Prove.Kept.PutView

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept

/-- The `F_NRES` bit (bit 10) of the header unit of node `h`: `true` = the node is not known to resolve. -/
def nres (us : List (BitVec 32)) (h : Nat) : Bool := (us.getD h 0#32).toNat / 1024 % 2 == 1

def putT1 (us : List (BitVec 32)) (h v : Nat) : List (BitVec 32) := us.set (h + 4) (BitVec.ofNat 32 v)

def putT2 (us : List (BitVec 32)) (h v : Nat) : List (BitVec 32) := us.set (h + 5) (BitVec.ofNat 32 v)

/-- The text's 12-byte test: the low byte of unit `h` (the tag) is 5, 6 or 7 (E_APP, E_LAM, E_PI). -/
def smallU (us : List (BitVec 32)) (h : Nat) : Bool :=
  5 ≤ (us.getD h 0#32).toNat % 256 && (us.getD h 0#32).toNat % 256 ≤ 7

theorem putT1_getD_other {us : List (BitVec 32)} {h j : Nat} (v : Nat) (hj : j ≠ h + 4) :
    (putT1 us h v).getD j 0#32 = us.getD j 0#32 := by
  simp only [putT1, List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · omega
  · rfl

theorem putT2_getD_other {us : List (BitVec 32)} {h j : Nat} (v : Nat) (hj : j ≠ h + 5) :
    (putT2 us h v).getD j 0#32 = us.getD j 0#32 := by
  simp only [putT2, List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · omega
  · rfl

/-- The write at unit `h + 4` does not move the `F_NRES` bit of unit `h`. -/
theorem nres_putT1_self (us : List (BitVec 32)) (h v : Nat) : nres (putT1 us h v) h = nres us h := by
  simp only [nres]; rw [putT1_getD_other v (by omega)]

/-- The write at unit `h + 5` does not move the `F_NRES` bit of unit `h`. -/
theorem nres_putT2_self (us : List (BitVec 32)) (h v : Nat) : nres (putT2 us h v) h = nres us h := by
  simp only [nres]; rw [putT2_getD_other v (by omega)]

/-- Nor the tag byte of unit `h`. -/
theorem smallU_putT1_self (us : List (BitVec 32)) (h v : Nat) : smallU (putT1 us h v) h = smallU us h := by
  simp only [smallU]; rw [putT1_getD_other v (by omega)]

theorem smallU_putT2_self (us : List (BitVec 32)) (h v : Nat) : smallU (putT2 us h v) h = smallU us h := by
  simp only [smallU]; rw [putT2_getD_other v (by omega)]

end ConLecheX86.F2.Prove.Kept
