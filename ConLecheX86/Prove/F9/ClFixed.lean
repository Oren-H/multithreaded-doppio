import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Isa.LinkTopHeap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Prove.F10.FrMain (Args preA preLenA)
open ConLecheX86.Prove.F10.BiInit (BiTabs)
open ConLecheX86.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Prove.F1.PgView (lineF LRo_plain)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Model.Layout (S_TAIL_BASE S_IN S_IN_LEN W_TAIL C_PBUF)

namespace ConLecheX86.Prove.F9.ClCheck.Fix

variable [XHost]

/-! ## The two halves of `Fixed` -/

omit [XHost] in
theorem bytesOf_length (b : ByteArray) : (bytesOf b).length = b.size := by
  simp only [bytesOf, List.length_map, Array.length_toList]
  rfl

omit [XHost] in
theorem dup_keep {D P X : SepProp} (hD : ROPlain D) (h1 : P ⊢ D ∗ X) (h2 : D ∗ X ⊢ P) : P ⊢ D ∗ P := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left (Lend.dup hD)) ?_)
  rw [sepConj_assoc]; exact sepConj_mono_right h2

theorem ro_chunk_keep {code ro : Program} {k0 k1 : Nat} (D X : SepProp) (hD : ROPlain D)
    (hsplit : textImage code ro k0 k1 = D ∗ X) :
    textImage code ro k0 k1 ⊢ D ∗ textImage code ro k0 k1 :=
  dup_keep hD (Entails.of_eq hsplit) (Entails.of_eq hsplit.symm)

theorem ro3_chunk_keep {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (D X : SepProp) (hD : ROPlain D)
    (hsplit : textImage code ro k0 k1 = D ∗ X) :
    RO3 code ro k0 k1 a ⊢ D ∗ RO3 code ro k0 k1 a := by
  simp only [RO3]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (ro_chunk_keep D X hD hsplit))) ?_
  xentU

/-- `Desc.DescImg`, the five descriptor tables of `pi_desc.s`, is read-only. -/
theorem roPlain_descImg : ROPlain ConLecheX86.Prove.F1.Desc.DescImg := by
  unfold ConLecheX86.Prove.F1.Desc.DescImg
  exact (ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
      (ROPlain.pointsToWords64RO _ _))))

/-! ## The conjunct -/

end ConLecheX86.Prove.F9.ClCheck.Fix
