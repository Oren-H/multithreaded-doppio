import ConLecheX86.Prove.F11.Iota.MinorsFromMem
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86Text.F11IotaRead1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.G4Callees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.MinorsFrom

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_ex wpS_sat_pure wpS_sat_ent callEntry_r14' callEntry_rdi
  callEntry_rdi' end_any' roomOK_alloc memRegion_words32 frame7)

section Forms

variable [XHost]

def sigMFX (nd : Nat) : ISig MF (List Nat) :=
  { sigMF0 nd with
    regs := fun σ x t => (sigMF0 nd).regs σ x t ∧ MFExtra x
    need := 64 + nd }

variable (T : TierI)

end Forms

/-! ## The cut table -/

variable [XHost] (T : TierI)

/-! ## The entry: the prologue, the allocation, the loop's start -/

omit [XHost] in
theorem round8_4n (n : Nat) : round8 (4 * n) = 8 * ((n + 1) / 2) := by
  unfold round8; omega

omit [XHost] in
theorem ent_conv {P A B Q : SepProp} (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : P ⊢ B ∗ Q :=
  entails_trans he (sepConj_mono_left hab)

omit [XHost] in
/-- A word of the assertion seen as its eight bytes, any contents. -/
theorem sat_pts_mr {m : Mem 64} {P Q : SepProp} (a v : BitVec 64) (hm : m ⊨ P) (he : P ⊢ (a ↦₆₄ v) ∗ Q) :
    m ⊨ memRegion a 8 ∗ Q :=
  SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion a v)) (SepProp.Satisfies.mono he hm)

omit [XHost] in
/-- The buffer: `8 ⌈n/2⌉` bytes as `2 ⌈n/2⌉` u32 cells. -/
theorem buf_cells (a : BitVec 64) (n : Nat) (h : 8 * ((n + 1) / 2) ≤ 2 ^ 64) :
    memRegion a (8 * ((n + 1) / 2)) ⊢ ∃∗ old : List (BitVec 32), ⌜old.length = 2 * ((n + 1) / 2)⌝ ∗
      X86WP.Heap.pointsToWords32 a old := by
  rw [show 8 * ((n + 1) / 2) = 4 * (2 * ((n + 1) / 2)) by omega]
  exact memRegion_words32 _ a (by omega)

end ConLecheX86.Prove.F11.Iota.MinorsFrom
