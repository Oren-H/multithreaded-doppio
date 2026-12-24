import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16

namespace ConLecheX86.F2.Prove.F1.FrParseC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.FrParseC16
variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem lend_split_fk (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

omit [XHost] in
theorem lends_bytes_fk (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ₛ bs) (a ↦ᵣ bs) :=
  fun h hh => Lends.pointsToBytes a bs (pointsToBytes_length hh) h hh

omit [XHost] in
theorem noro_words32_fk (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih => rw [X86WP.Heap.pointsToWords32_cons]; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem noro_words32s_fk (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih => rw [ConLecheX86.Prove.Store.pointsToWords32_cons]; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
/-- The cells of the reader's masks hold no read-only cell. -/
theorem noro_maskCells_fk (S e : BitVec 64) (xm lm : List (BitVec 32)) (T : ConLecheX86.F2.Prove.F1.Masks.NTab) (xl : Nat) :
    SepProp.NoRO (ConLecheX86.Prove.F1.Apply.MaskCells S e xm lm T xl) := by
  unfold ConLecheX86.Prove.F1.Apply.MaskCells
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    with_reducible exact noro_words32_fk _ _ | with_reducible exact noro_words32s_fk _ _ | apply SepProp.NoRO.sepConj)

omit [XHost] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem noro_pcells_fk (hV : ∀ S vi, SepProp.NoRO (V.cells S vi)) (B S : BitVec 64) (q : PImg V W) :
    SepProp.NoRO (PCells V W B S q) := by
  simp only [PCells, StoreCells2, HotCells, HotCellsApp2, HotCellsLam2, HotCellsPi2, IdCells]
  repeat' with_reducible apply SepProp.NoRO.sepConj
  all_goals first | with_reducible exact SepProp.NoRO.pointsTo64 _ _ | with_reducible exact SepProp.NoRO.pointsTo8 _ _ | with_reducible exact SepProp.NoRO.pointsToWords64 _ _ |
    with_reducible exact noro_maskCells_fk _ _ _ _ _ _ | with_reducible exact noro_words32_fk _ _ | with_reducible exact noro_words32s_fk _ _ | with_reducible exact SepProp.NoRO.pointsTo32 _ _ | exact hV _ _ | exact W.noRO _ _

omit [XHost] in
theorem dup_fk {D P X : SepProp} (hD : ROPlain D) (h1 : P ⊢ D ∗ X) (h2 : D ∗ X ⊢ P) : P ⊢ D ∗ P := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left (Lend.dup hD)) ?_)
  rw [sepConj_assoc]; exact sepConj_mono_right h2

omit [XHost] in
theorem ofNat_add3_fk (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The callee's stack at a call from a cut of `fr_parse` (`rsp` = `r`, the entry's `rsp` `r + 40`). -/
theorem stk_fk {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 40#64) (hstk : StackAt (dc + 48) tr) :
    StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 40#64 - BitVec.ofNat 64 (dc + 48) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

/-- Everything in front of the frame `R` is dropped into `anyHeap`. -/
macro "fk_drop " h:ident : tactic =>
  `(tactic| (simp only [sepConj_assoc] at $h:ident; repeat (first | with_reducible exact $h:ident | replace $h:ident := any_absorb $h:ident)))

end ConLecheX86.F2.Prove.F1.FrParseC16
