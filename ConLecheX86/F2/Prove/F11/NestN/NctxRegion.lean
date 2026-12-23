import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

theorem memRegion_words64 : ∀ (n : Nat) (a : BitVec 64), 8 * n ≤ 2 ^ 64 →
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws)
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro [])
    rw [pointsToWords64_nil, sepConj_emp]
    exact Entails.pure_right_only rfl (SepProp.entails_refl _)
  | n + 1, a, h => by
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, memRegion_split a 8 (8 * n) (by omega), memRegion_eight]
    refine SepProp.entails_trans
      (sepConj_mono_right (memRegion_words64 n (a + BitVec.ofNat 64 8) (by omega))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: ws))
    rw [pointsToWords64_cons, sepConj_pure_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact SepProp.entails_refl _

/-- **A region given up to `anyHeap`.** -/
theorem memRegion_anyHeap (a : BitVec 64) (n : Nat) : memRegion a n ⊢ SepProp.anyHeap := by
  intro _ _
  trivial

theorem nctx_room_split (X : BitVec 64) (n m : Nat) (hn : 128 + 12 * n ≤ m) (hm : m ≤ 2 ^ 64) :
    memRegion X m ⊢
      (∃∗ cw : List (BitVec 64), ⌜cw.length = 16⌝ ∗ (X ↦₆₄* cw)) ∗
      ((∃∗ a1 : List (BitVec 32), ⌜a1.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 128) a1) ∗
       ((∃∗ a2 : List (BitVec 32), ⌜a2.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * n)) a2) ∗
        ((∃∗ a3 : List (BitVec 32), ⌜a3.length = n⌝ ∗
          X86WP.Heap.pointsToWords32
            (X + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (4 * n)) a3) ∗
         SepProp.anyHeap))) := by
  rw [show m = 128 + (m - 128) by omega, memRegion_split X 128 (m - 128) (by omega)]
  refine sepConj_mono ?_ ?_
  · exact memRegion_words64 16 X (by omega)
  rw [show m - 128 = 4 * n + (m - 128 - 4 * n) by omega,
    memRegion_split (X + BitVec.ofNat 64 128) (4 * n) (m - 128 - 4 * n) (by omega)]
  refine sepConj_mono (memRegion_words32 n _ (by omega)) ?_
  rw [show m - 128 - 4 * n = 4 * n + (m - 128 - 8 * n) by omega,
    memRegion_split (X + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * n)) (4 * n) (m - 128 - 8 * n) (by omega)]
  refine sepConj_mono (memRegion_words32 n _ (by omega)) ?_
  rw [show m - 128 - 8 * n = 4 * n + (m - 128 - 12 * n) by omega,
    memRegion_split (X + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (4 * n)) (4 * n)
      (m - 128 - 12 * n) (by omega)]
  exact sepConj_mono (memRegion_words32 n _ (by omega)) (memRegion_anyHeap _ _)

/-- Two offsets from one base folded into one. -/
theorem fold_addr (X : BitVec 64) (a b : Nat) :
    X + BitVec.ofNat 64 a + BitVec.ofNat 64 b = X + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  rw [BitVec.ofNat_add_ofNat]

theorem nctx_room_split_folded (X : BitVec 64) (n r : Nat) (hm : 128 + 12 * n + r ≤ 2 ^ 64) :
    memRegion X (128 + 12 * n + r) ⊢
      (∃∗ cw : List (BitVec 64), ⌜cw.length = 16⌝ ∗ (X ↦₆₄* cw)) ∗
      ((∃∗ nm : List (BitVec 32), ⌜nm.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 128) nm) ∗
       ((∃∗ nx : List (BitVec 32), ⌜nx.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 (128 + 4 * n)) nx) ∗
        ((∃∗ fm : List (BitVec 32), ⌜fm.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 (128 + 8 * n)) fm) ∗
         memRegion (X + BitVec.ofNat 64 (128 + 12 * n)) r))) := by
  rw [show 128 + 12 * n + r = 128 + (4 * n + (4 * n + (4 * n + r))) by omega,
    memRegion_split X 128 (4 * n + (4 * n + (4 * n + r))) (by omega)]
  refine sepConj_mono (memRegion_words64 16 X (by omega)) ?_
  rw [memRegion_split (X + BitVec.ofNat 64 128) (4 * n) (4 * n + (4 * n + r)) (by omega),
    fold_addr X 128 (4 * n)]
  refine sepConj_mono (memRegion_words32 n _ (by omega)) ?_
  rw [memRegion_split (X + BitVec.ofNat 64 (128 + 4 * n)) (4 * n) (4 * n + r) (by omega),
    fold_addr X (128 + 4 * n) (4 * n), show 128 + 4 * n + 4 * n = 128 + 8 * n by omega]
  refine sepConj_mono (memRegion_words32 n _ (by omega)) ?_
  rw [memRegion_split (X + BitVec.ofNat 64 (128 + 8 * n)) (4 * n) r (by omega),
    fold_addr X (128 + 8 * n) (4 * n), show 128 + 8 * n + 4 * n = 128 + 12 * n by omega]
  exact sepConj_mono (memRegion_words32 n _ (by omega)) (SepProp.entails_refl _)

/-- The same cut at the exact size `ib_alloc` hands back for an NCTX of `n` members. -/
theorem nctx_room_split_round8 (X : BitVec 64) (n : Nat) (hn : 128 + 12 * n + 7 ≤ 2 ^ 64) :
    memRegion X (round8 (128 + 12 * n)) ⊢
      (∃∗ cw : List (BitVec 64), ⌜cw.length = 16⌝ ∗ (X ↦₆₄* cw)) ∗
      ((∃∗ nm : List (BitVec 32), ⌜nm.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 128) nm) ∗
       ((∃∗ nx : List (BitVec 32), ⌜nx.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 (128 + 4 * n)) nx) ∗
        ((∃∗ fm : List (BitVec 32), ⌜fm.length = n⌝ ∗
          X86WP.Heap.pointsToWords32 (X + BitVec.ofNat 64 (128 + 8 * n)) fm) ∗
         memRegion (X + BitVec.ofNat 64 (128 + 12 * n)) (round8 (128 + 12 * n) - (128 + 12 * n))))) := by
  obtain ⟨r, hr, hr7⟩ : ∃ r, round8 (128 + 12 * n) = 128 + 12 * n + r ∧ r ≤ 7 :=
    ⟨round8 (128 + 12 * n) - (128 + 12 * n), by unfold round8; omega, by unfold round8; omega⟩
  rw [hr, show 128 + 12 * n + r - (128 + 12 * n) = r by omega]
  exact nctx_room_split_folded X n r (by omega)

end ConLecheX86.F2.Prove.F11.NestN.Nctx
