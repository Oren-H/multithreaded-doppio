import ConLecheX86.Prove.F11.G4T.KSpec
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.F11.G4T.K53Erase
import ConLecheX86.Prove.F11.G4T.MajorOfMem
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.G4T.K53

open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (tagOf_const viewConst_const spine_model getAppFn_hit
  getAppArgs_hit numArgsS_len tagOf_other)

/-! ## The model: the rest of `targetK53` at the cuts -/

section Model

variable (T : TierI)

end Model

/-! ## The code: the file's first function -/


/-! ## The argument records opened -/

section Machine

variable [XHost]

/-! ## The frame: 120 bytes of slots and the four saved words below the return cell -/

variable (T : TierI)

/-- A W_IB list with its alignment bytes. -/
def Lst (a : BitVec 64) (vs : List (BitVec 32)) : SepProp :=
  IbList a vs ∗ memRegion (a + BitVec.ofNat 64 (4 * vs.length)) (round8 (4 * vs.length) - 4 * vs.length)

/-- The room's top after a list of `n` handles at `a`. -/
abbrev nx (a : BitVec 64) (n : Nat) : BitVec 64 := a + BitVec.ofNat 64 (round8 (4 * n))

/-! ## The cuts -/

end Machine

/-! ## Frame and room lemmas -/

section Lemmas

variable [XHost]

/-- `nx` as a number, when the list fits. -/
theorem nx_toNat {a : BitVec 64} {n : Nat} (h : a.toNat + round8 (4 * n) < 2 ^ 64) :
    (nx a n).toNat = a.toNat + round8 (4 * n) := by
  simp only [nx, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show round8 (4 * n) < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt h

/-- A W_IB list with its alignment bytes is its `round8` bytes. -/
theorem lst_region (a : BitVec 64) (vs : List (BitVec 32)) (h : a.toNat + round8 (4 * vs.length) ≤ 2 ^ 64) :
    Lst a vs ⊢ memRegion a (round8 (4 * vs.length)) := by
  unfold Lst
  have hl := K53Erase.le_round8 (4 * vs.length)
  have hs := memRegion_split a (4 * vs.length) (round8 (4 * vs.length) - 4 * vs.length) (by omega)
  rw [Nat.add_sub_cancel' hl] at hs
  rw [hs]
  exact sepConj_mono_left (IbTargetMajorOf.ibl_region a vs (by omega))

/-- Two adjacent byte runs `[a, b)` and `[b, c)` are `[a, c)`. -/
theorem region_join (a b c : BitVec 64) (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  rw [IbTargetMajorOf.region_cut a b (b.toNat - a.toNat) (c.toNat - b.toNat) (c.toNat - a.toNat) ?_ (by omega)
    (by omega)]
  · exact SepProp.entails_refl _
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- A byte run `[a, b)` and a W_IB list at `b` are the bytes `[a, nx b |vs|)`. -/
theorem lst_join (a b : BitVec 64) (vs : List (BitVec 32)) (hab : a.toNat ≤ b.toNat)
    (h : b.toNat + round8 (4 * vs.length) < 2 ^ 64) :
    memRegion a (b.toNat - a.toNat) ∗ Lst b vs ⊢ memRegion a ((nx b vs.length).toNat - a.toNat) := by
  have e := nx_toNat (a := b) (n := vs.length) h
  refine SepProp.entails_trans (sepConj_mono_right (lst_region b vs (by omega))) ?_
  have := region_join a b (nx b vs.length) hab (by omega)
  rw [e, show b.toNat + round8 (4 * vs.length) - b.toNat = round8 (4 * vs.length) by omega] at this
  rw [e]; exact this

end Lemmas

section NoccTmp

end NoccTmp

section Regions

variable (T : TierI) [XHost]

end Regions

end ConLecheX86.Prove.F11.G4T.K53
