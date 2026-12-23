import ConLecheX86.Prove.F11.G2.ConsCtors
import ConLecheX86.Compose.Bridge.Ovl

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.ConsAfterDesc

open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.G2.ConsCtors

/-! ## Small facts -/

/-- A word list is owned bytes. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w ws ih =>
    have hl : 8 * (w :: ws).length = 8 + 8 * ws.length := by simp only [List.length_cons]; omega
    have h' : 8 * ws.length ≤ 2 ^ 64 := by rw [hl] at h; omega
    rw [pointsToWords64_cons, hl, memRegion_split a 8 _ (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ h')

/-- The descriptor's eight words are its 64 bytes. -/
theorem descW_region (d : BitVec 64) (cw hdr e : List (BitVec 64)) :
    (d ↦₆₄* descW cw hdr e) ⊢ memRegion d 64 := by
  have h := words_region d (descW cw hdr e) (by rw [show (descW cw hdr e).length = 8 from rfl]; omega)
  rwa [show 8 * (descW cw hdr e).length = 64 from rfl] at h

/-- The next constructor's CS entry. -/
theorem csaddr_succ (hdr e : List (BitVec 64)) (j : Nat) :
    CsAddr hdr e j + 24#64 = CsAddr hdr e (j + 1) := by
  unfold CsAddr
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The counter cell after `decq`. -/
theorem cnt_dec (n j : Nat) (hj : j < n) (_hn : n < 2 ^ 32) :
    BitVec.ofNat 64 (n - j) - 1#64 = BitVec.ofNat 64 (n - (j + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `xabsorb h`: a callee's give-up frame absorbed into `anyHeap`, whatever the frame's factor count. -/
macro "xabsorb " h:term : tactic =>
  `(tactic| first
    | exact $h
    | ((iterate 1 apply any_absorb); exact $h)
    | ((iterate 2 apply any_absorb); exact $h)
    | ((iterate 3 apply any_absorb); exact $h)
    | ((iterate 4 apply any_absorb); exact $h)
    | ((iterate 5 apply any_absorb); exact $h)
    | ((iterate 6 apply any_absorb); exact $h)
    | ((iterate 7 apply any_absorb); exact $h)
    | ((iterate 8 apply any_absorb); exact $h)
    | ((iterate 9 apply any_absorb); exact $h)
    | ((iterate 10 apply any_absorb); exact $h)
    | ((iterate 11 apply any_absorb); exact $h)
    | ((iterate 12 apply any_absorb); exact $h)
    | ((iterate 13 apply any_absorb); exact $h)
    | ((iterate 14 apply any_absorb); exact $h)
    | ((iterate 15 apply any_absorb); exact $h)
    | ((iterate 16 apply any_absorb); exact $h)
    | ((iterate 17 apply any_absorb); exact $h)
    | ((iterate 18 apply any_absorb); exact $h)
    | ((iterate 19 apply any_absorb); exact $h)
    | ((iterate 20 apply any_absorb); exact $h))

variable [XHost] (T : TierI)

/-! ## The obligation -/

end ConLecheX86.Prove.F11.G2.ConsAfterDesc
