import ConLecheX86.Prove.F9.ClPartsEL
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

/-- The cells of `Fixed` that come from the layout: the TAIL buffer (as the zero bytes the boot left) and the
three state words `S_TAIL_BASE`, `S_IN`, `S_IN_LEN`, with the values `entry_layout` leaves. -/
def FixOwn (a : CallArgs) : SepProp :=
  zbytes (at' (Wof a) W_TAIL) C_PBUF ∗ ((Wof a + 744#64) ↦₆₄ at' (Wof a) W_TAIL) ∗
    ((Wof a + 1408#64) ↦₆₄ a.inp) ∗ ((Wof a + 520#64) ↦₆₄ BitVec.ofNat 64 a.b.size)

/-- The read-only chunks of `Fixed` that are images of `.rodata` runs: the nil cell, the line reader's tables
(`lineF.ro` = `PgView.LRo`), the prelude's bytes and their length word. The input's bytes are not here: they
are a conjunct of `RO3` on their own. -/
def RoFix (preB : List (BitVec 8)) : SepProp :=
  (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ lineF.ro ∗
    (preA ↦ᵣ preB) ∗ (preLenA ↦₆₄ᵣ BitVec.ofNat 64 preB.length)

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
