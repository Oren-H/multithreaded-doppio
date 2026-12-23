import ConLecheX86.Prove.F11.DpinsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R6

theorem drop7 {A1 A2 A3 A4 A5 A6 A7 R : SepProp} {m : DataMem}
    (hm : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ R) : m ⊨ anyHeap ∗ R := by
  have h := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
  exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb h)))))

/-- The cell `j` of an owned u32 list at the address `a + j * 4` (a scaled-index load). -/
theorem w32_cellB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    W32 a vs = ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
      (W32 a (vs.take j.toNat) ∗ W32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mul_comm]
  have := ConLecheX86.Prove.Store.words32_cell a vs j.toNat hj
  rw [e] at this; exact this

/-- The live list's bytes are readable: they lie in the room the entry's access facts give. -/
theorem rdList {rt rl L top : BitVec 64} {lv : List (BitVec 32)} (hw : WrOK rt (rl.toNat - rt.toNat))
    (h1 : rt.toNat ≤ L.toNat) (h2 : L.toNat + 4 * lv.length ≤ top.toNat) (h3 : top.toNat ≤ rl.toNat) :
    RdOK L (4 * lv.length) :=
  RdOK.within_wr hw (by have := L.isLt; have := rt.isLt; simp only [BitVec.toNat_sub]; omega)

/-- One more round of an outer loop: `(n - c) * A` splits off one `A`. -/
theorem mul_step {n c A : Nat} (h : c < n) : (n - c) * A = (n - (c + 1)) * A + A := by
  rw [show n - c = (n - (c + 1)) + 1 by omega, Nat.succ_mul]

/-- A 32-bit counter's increment, read back (`addl $1`, zero-extended). -/
theorem inc32 {r : BitVec 64} {q : Nat} (hr : r.toNat = q) (hq : q + 1 < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r + 1#32)).toNat = q + 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hr]
  rw [Nat.mod_eq_of_lt (a := q) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A 32-bit counter's decrement, read back (`subl $1`, zero-extended). -/
theorem dec32 {r : BitVec 64} {q : Nat} (hr : r.toNat = q) (hq : q < 2 ^ 32) (h0 : 0 < q) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32)).toNat = q - 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hr]
  rw [Nat.mod_eq_of_lt (a := q) (by omega)]
  omega

/-- The 32-bit compare of two numbers below `2^32`. -/
theorem ult32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = decide (x.toNat < y.toNat) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- The scan pointer one entry on. -/
theorem rsi_step (b : BitVec 64) (c : Nat) :
    b + BitVec.ofNat 64 (48 * c) + 48#64 = b + BitVec.ofNat 64 (48 * (c + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The value of a list's cell named by a handle in it. -/
theorem getD_mem_of {l : List Nat} {j : Nat} (h : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem wpS_pure3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B X F : SepProp} {φ : Prop} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (X ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ X) ∗ F))) := fun m hm => by
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm] at hm
  obtain ⟨hh, hh2, hk⟩ := hm
  rw [pure_sepConj] at hh2
  exact h hh2.1 m ⟨hh, hh2.2, hk⟩

/-- An existential with a pure part in the sixth factor of a cut's memory, pulled to the front. -/
theorem ex_mid6 {α : Type} {A1 A2 A3 A4 A5 A7 R : SepProp} {Φ : α → Prop} {X : α → SepProp} :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ (∃∗ v, ⌜Φ v⌝ ∗ X v) ∗ A7 ∗ R) ⊢
      ∃∗ v, ⌜Φ v⌝ ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ X v ∗ A7 ∗ R) := by
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun v => Entails.sepExists_right v ?_
  rw [sepConj_assoc (⌜Φ v⌝) (X v), sepConj_pure_left_comm A5, sepConj_pure_left_comm A4,
    sepConj_pure_left_comm A3, sepConj_pure_left_comm A2, sepConj_pure_left_comm A1]
  exact entails_refl _

end R6

end ConLecheX86.Prove.F11.Pins
