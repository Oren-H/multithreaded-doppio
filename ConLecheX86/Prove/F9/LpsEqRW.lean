import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.Halves
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.LpsEqRW

/-- The ghost values: list `a` (`av` at `pa`), its slice of `na` cells from cell `ia`; list `b` likewise. -/
structure Args where
  pa : BitVec 64
  av : List (BitVec 32)
  ia : Nat
  na : Nat
  pb : BitVec 64
  bv : List (BitVec 32)
  ib : Nat
  nb : Nat

/-- The slice of `n` cells from cell `i`. -/
def sl (v : List (BitVec 32)) (i n : Nat) : List (BitVec 32) := (v.drop i).take n

theorem sl_length {v : List (BitVec 32)} {i n : Nat} (h : i + n ≤ v.length) : (sl v i n).length = n := by
  simp only [sl, List.length_take, List.length_drop]; omega

variable [XHost]

/-- **`lps_eq` on two slices of two read-write u32 lists**: `rdi`/`rsi` the first slice (address, count),
`rdx`/`rcx` the second; `rax = 1` exactly when the two slices are equal; both lists unchanged. -/
def lpsEqRWC : Contract Args where
  pre x _ := (x.pa ↦₃₂* x.av) ∗ (x.pb ↦₃₂* x.bv)
  args x t := t.regs.rdi.toBitVec = x.pa + BitVec.ofNat 64 (4 * x.ia) ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 x.na ∧
    t.regs.rdx.toBitVec = x.pb + BitVec.ofNat 64 (4 * x.ib) ∧
    t.regs.rcx.toBitVec = BitVec.ofNat 64 x.nb ∧
    x.ia + x.na ≤ x.av.length ∧ x.ib + x.nb ≤ x.bv.length ∧ x.na < 2 ^ 60 ∧ x.nb < 2 ^ 60
  post x _ _ := (x.pa ↦₃₂* x.av) ∗ (x.pb ↦₃₂* x.bv)
  res x t s := s.regs.rax.toBitVec = (if sl x.av x.ia x.na = sl x.bv x.ib x.nb then 1#64 else 0#64) ∧
    LpsEq.Untouched t s
  acc x _ := RdOK (x.pa + BitVec.ofNat 64 (4 * x.ia)) (4 * x.na) ∧
    RdOK (x.pb + BitVec.ofNat 64 (4 * x.ib)) (4 * x.nb)

/-- What the caller lends: the two lists of `lps_eq`'s ghost value, read-write. -/
def own (x : LpsEq.Args) (_ : MachineData) : SepProp := (x.pa ↦₃₂* x.as) ∗ (x.pb ↦₃₂* x.bs)

/-- What `lps_eq` sees: the same lists, read-only. -/
def lent (x : LpsEq.Args) (_ : MachineData) : SepProp := (x.pa ↦₃₂ᵣ* x.as) ∗ (x.pb ↦₃₂ᵣ* x.bs)

/-- `lps_eq` with its two lists lent from read-write cells. -/
theorem lent_meets {e : Int64} (h : LpsEq.lpsEqC.Meets 0 e) :
    (lendC LpsEq.lpsEqC own (fun _ _ => emp) (fun _ _ _ => emp)).Meets 0 e :=
  meets_lend h own lent _ _ (fun _ _ => Lends.sepConj (lends_words32 _ _) (lends_words32 _ _))
    (fun _ _ => by rw [sepConj_emp]; exact SepProp.entails_refl _)
    (fun _ _ _ => by rw [emp_sepConj]; exact entails_anyHeap _) (fun _ _ _ => NoRO.emp)

/-- The rest of the two lists beside the slices. -/
def rest (y : Args) : SepProp :=
  ((y.pa ↦₃₂* y.av.take y.ia) ∗ ((y.pa + BitVec.ofNat 64 (4 * (y.ia + y.na))) ↦₃₂* y.av.drop (y.ia + y.na))) ∗
    ((y.pb ↦₃₂* y.bv.take y.ib) ∗ ((y.pb + BitVec.ofNat 64 (4 * (y.ib + y.nb))) ↦₃₂* y.bv.drop (y.ib + y.nb)))

omit [XHost] in
theorem split_eq (y : Args) (hA : y.ia + y.na ≤ y.av.length) (hB : y.ib + y.nb ≤ y.bv.length) :
    ((y.pa ↦₃₂* y.av) ∗ (y.pb ↦₃₂* y.bv)) =
      ((((y.pa + BitVec.ofNat 64 (4 * y.ia)) ↦₃₂* sl y.av y.ia y.na) ∗
        ((y.pb + BitVec.ofNat 64 (4 * y.ib)) ↦₃₂* sl y.bv y.ib y.nb)) ∗ emp) ∗ rest y := by
  rw [words32_slice y.pa y.av y.ia y.na hA, words32_slice y.pb y.bv y.ib y.nb hB, sepConj_emp]
  simp only [rest, sl]
  ac_rfl

theorem lpsEqRW_meets {e : Int64} (h : LpsEq.lpsEqC.Meets 0 e) : lpsEqRWC.Meets 0 e := by
  refine (lent_meets h).refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hdi, hsi, hdx, hcx, hA, hB, h60a, h60b⟩ := hargs
  refine ⟨⟨y.pa + BitVec.ofNat 64 (4 * y.ia), y.pb + BitVec.ofNat 64 (4 * y.ib), sl y.av y.ia y.na,
    sl y.bv y.ib y.nb⟩, rest y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (y.pa ↦₃₂* y.av) ∗ (y.pb ↦₃₂* y.bv) ⊢ _
    rw [split_eq y hA hB]
    exact SepProp.entails_refl _
  · refine ⟨hdi, ?_, hdx, ?_, ?_, ?_⟩
    · rw [hsi, sl_length hA]
    · rw [hcx, sl_length hB]
    · rw [sl_length hA]; exact h60a
    · rw [sl_length hB]; exact h60b
  · show RdOK _ (4 * (sl y.av y.ia y.na).length) ∧ RdOK _ (4 * (sl y.bv y.ib y.nb).length)
    rw [sl_length hA, sl_length hB]; exact hacc
  · intro s
    show _ ⊢ (y.pa ↦₃₂* y.av) ∗ (y.pb ↦₃₂* y.bv)
    rw [split_eq y hA hB]
    exact SepProp.entails_refl _
  · intro s hr; exact hr
  · intro a s he; exact he.elim

end ConLecheX86.Prove.F9.LpsEqRW
