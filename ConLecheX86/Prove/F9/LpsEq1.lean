import ConLecheX86.Prove.F9.PinListPass2Base

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.PinList

/-! ## Read-only u32 lists: a slice, and duplicability -/

theorem eq1_words32RO_slice (a : BitVec 64) (vs : List (BitVec 32)) (i n : Nat) (h : i + n ≤ vs.length) :
    (a ↦₃₂ᵣ* vs) = (a ↦₃₂ᵣ* vs.take i) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* (vs.drop i).take n) ∗
      ((a + BitVec.ofNat 64 (4 * (i + n))) ↦₃₂ᵣ* vs.drop (i + n)) := by
  have e1 := words32RO_append a (vs.take i) (vs.drop i)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at e1
  have e2 := words32RO_append (a + BitVec.ofNat 64 (4 * i)) ((vs.drop i).take n) ((vs.drop i).drop n)
  rw [List.take_append_drop, List.length_take_of_le (by simp; omega), List.drop_drop] at e2
  rw [e1, e2]
  have e3 : a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * n) = a + BitVec.ofNat 64 (4 * (i + n)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  rw [e3]

/-- **A read-only u32 list is made of read-only byte cells only**, so it may be held twice
(`X86WP.Heap.Lend.dup`); the read-only 64-bit form is `ROPlain.pointsToWords64RO`. -/
theorem eq1_roPlain_words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

/-! ## The two slices inside two read-only copies of the list -/

/-- The rest of each read-only copy of the list beside its slice. -/
def eq1_rest (y : Args1) : SepProp :=
  ((y.p ↦₃₂ᵣ* y.v.take y.ia) ∗ ((y.p + BitVec.ofNat 64 (4 * (y.ia + y.na))) ↦₃₂ᵣ* y.v.drop (y.ia + y.na))) ∗
    ((y.p ↦₃₂ᵣ* y.v.take y.ib) ∗ ((y.p + BitVec.ofNat 64 (4 * (y.ib + y.nb))) ↦₃₂ᵣ* y.v.drop (y.ib + y.nb)))

/-- **Two read-only copies of the list are the two slices and the rest.** The two slices may overlap in the
list; they lie apart here because each is cut out of its own copy. -/
theorem eq1_split (y : Args1) (hA : y.ia + y.na ≤ y.v.length) (hB : y.ib + y.nb ≤ y.v.length) :
    ((y.p ↦₃₂ᵣ* y.v) ∗ (y.p ↦₃₂ᵣ* y.v)) =
      (((y.p + BitVec.ofNat 64 (4 * y.ia)) ↦₃₂ᵣ* LpsEqRW.sl y.v y.ia y.na) ∗
        ((y.p + BitVec.ofNat 64 (4 * y.ib)) ↦₃₂ᵣ* LpsEqRW.sl y.v y.ib y.nb)) ∗ eq1_rest y := by
  simp only [eq1_rest, LpsEqRW.sl]
  have e : ((y.p ↦₃₂ᵣ* y.v) ∗ (y.p ↦₃₂ᵣ* y.v)) =
      (((y.p ↦₃₂ᵣ* y.v.take y.ia) ∗
          (((y.p + BitVec.ofNat 64 (4 * y.ia)) ↦₃₂ᵣ* (y.v.drop y.ia).take y.na) ∗
            ((y.p + BitVec.ofNat 64 (4 * (y.ia + y.na))) ↦₃₂ᵣ* y.v.drop (y.ia + y.na)))) ∗
        ((y.p ↦₃₂ᵣ* y.v.take y.ib) ∗
          (((y.p + BitVec.ofNat 64 (4 * y.ib)) ↦₃₂ᵣ* (y.v.drop y.ib).take y.nb) ∗
            ((y.p + BitVec.ofNat 64 (4 * (y.ib + y.nb))) ↦₃₂ᵣ* y.v.drop (y.ib + y.nb))))) := by
    congr 1
    · exact eq1_words32RO_slice y.p y.v y.ia y.na hA
    · exact eq1_words32RO_slice y.p y.v y.ib y.nb hB
  rw [e]
  ac_rfl

/-! ## The three steps -/

variable [XHost]

/-- `lps_eq` on two slices of TWO READ-ONLY copies of one u32 list: the step `lpsEqC` is refined to before the
caller's read-write list is lent. -/
def eq1_lpsEqROC : Contract Args1 where
  pre x _ := (x.p ↦₃₂ᵣ* x.v) ∗ (x.p ↦₃₂ᵣ* x.v)
  args := lpsEq1C.args
  post x _ _ := (x.p ↦₃₂ᵣ* x.v) ∗ (x.p ↦₃₂ᵣ* x.v)
  res := lpsEq1C.res
  acc := lpsEq1C.acc

/-- **Step 1**: `lps_eq` on two slices of two read-only copies of one list, from `lpsEqC` alone. -/
theorem eq1_ro_meets {e : Int64} (h : LpsEq.lpsEqC.Meets 0 e) : eq1_lpsEqROC.Meets 0 e := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hdi, hsi, hdx, hcx, hA, hB, h60a, h60b⟩ := hargs
  refine ⟨⟨y.p + BitVec.ofNat 64 (4 * y.ia), y.p + BitVec.ofNat 64 (4 * y.ib),
    LpsEqRW.sl y.v y.ia y.na, LpsEqRW.sl y.v y.ib y.nb⟩, eq1_rest y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (y.p ↦₃₂ᵣ* y.v) ∗ (y.p ↦₃₂ᵣ* y.v) ⊢ _
    rw [eq1_split y hA hB]
    exact SepProp.entails_refl _
  · refine ⟨hdi, ?_, hdx, ?_, ?_, ?_⟩
    · rw [hsi, LpsEqRW.sl_length hA]
    · rw [hcx, LpsEqRW.sl_length hB]
    · rw [LpsEqRW.sl_length hA]; exact h60a
    · rw [LpsEqRW.sl_length hB]; exact h60b
  · show RdOK _ (4 * (LpsEqRW.sl y.v y.ia y.na).length) ∧ RdOK _ (4 * (LpsEqRW.sl y.v y.ib y.nb).length)
    rw [LpsEqRW.sl_length hA, LpsEqRW.sl_length hB]; exact hacc
  · intro s
    show _ ⊢ (y.p ↦₃₂ᵣ* y.v) ∗ (y.p ↦₃₂ᵣ* y.v)
    rw [eq1_split y hA hB]
    exact SepProp.entails_refl _
  · intro s hr; exact hr
  · intro a s he; exact he.elim

/-- What the caller lends: the one read-write u32 list. -/
def eq1_own (x : Args1) (_ : MachineData) : SepProp := X86WP.Heap.pointsToWords32 x.p x.v

/-- What `lps_eq` sees: the same list read-only, TWICE (read-only cells are duplicable). -/
def eq1_lent (x : Args1) (_ : MachineData) : SepProp := (x.p ↦₃₂ᵣ* x.v) ∗ (x.p ↦₃₂ᵣ* x.v)

omit [XHost] in
/-- **The one list lends itself read-only twice**: `lends_words32` then `Lend.dup`. -/
theorem eq1_lends_dup (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) ((a ↦₃₂ᵣ* vs) ∗ (a ↦₃₂ᵣ* vs)) :=
  (lends_words32 a vs).mono (Lend.dup (eq1_roPlain_words32RO a vs))

/-- **Step 2**: `lps_eq` with the one read-write list lent as two read-only copies. -/
theorem eq1_lent_meets {e : Int64} (h : eq1_lpsEqROC.Meets 0 e) :
    (lendC eq1_lpsEqROC eq1_own (fun _ _ => emp) (fun _ _ _ => emp)).Meets 0 e :=
  meets_lend h eq1_own eq1_lent _ _ (fun x _ => eq1_lends_dup x.p x.v)
    (fun _ _ => by rw [sepConj_emp]; exact SepProp.entails_refl _)
    (fun _ _ _ => by rw [emp_sepConj]; exact entails_anyHeap _) (fun _ _ _ => NoRO.emp)

theorem lpsEq1_meets {e : Int64} (h : LpsEq.lpsEqC.Meets 0 e) : lpsEq1C.Meets 0 e := by
  refine (eq1_lent_meets (eq1_ro_meets h)).refine ?_
  intro y t _ _ hargs hacc _
  refine ⟨y, emp, ?_, hargs, hacc, ?_, fun s hr => hr, fun a s he => he.elim⟩
  · show X86WP.Heap.pointsToWords32 y.p y.v ⊢ (eq1_own y t.noMem ∗ emp) ∗ emp
    simp only [eq1_own, sepConj_emp]
    exact SepProp.entails_refl _
  · intro s
    show (eq1_own y t.noMem ∗ emp) ∗ emp ⊢ X86WP.Heap.pointsToWords32 y.p y.v
    simp only [eq1_own, sepConj_emp]
    exact SepProp.entails_refl _

end ConLecheX86.Prove.F9.PinList
