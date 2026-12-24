import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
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
open X86WP (XHost)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## The allocated block, split as the five head cells and the tail -/

/-- **The block `ib_alloc` hands back, as the six pieces the head's five stores and the free tail want them**:
bytes 0-3 (`KEY_CNAME`), 4-7 (`KEY_LVLS`), 8-15 (`KEY_DS`), 16-19 (`KEY_NDS`), 20-23 (`KEY_NPC`), and the
parameters' area from byte 24 on. `R` is the rounded size, which is at least the 24 head bytes. -/
theorem keyBlock_split (K : BitVec 64) (R : Nat) (hR : 24 ≤ R) (hle : R ≤ 2 ^ 64) :
    memRegion K R = memRegion K 4 ∗ (memRegion (K + 4#64) 4 ∗ (memRegion (K + 8#64) 8 ∗
      (memRegion (K + 16#64) 4 ∗ (memRegion (K + 20#64) 4 ∗ memRegion (K + 24#64) (R - 24))))) := by
  rw [ConLecheX86.Prove.F11.Nest.GrowGroup.region_peel K (K + 4#64) 4 (R - 4) R (by lia) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      (by lia),
    ConLecheX86.Prove.F11.Nest.GrowGroup.region_peel (K + 4#64) (K + 8#64) 4 (R - 8) (R - 4) (by lia)
      (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia),
    ConLecheX86.Prove.F11.Nest.GrowGroup.region_peel (K + 8#64) (K + 16#64) 8 (R - 16) (R - 8) (by lia)
      (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia),
    ConLecheX86.Prove.F11.Nest.GrowGroup.region_peel (K + 16#64) (K + 20#64) 4 (R - 20) (R - 16) (by lia)
      (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia),
    ConLecheX86.Prove.F11.Nest.GrowGroup.region_peel (K + 20#64) (K + 24#64) 4 (R - 24) (R - 20) (by lia)
      (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)]

/-- The same, with the rounded size written as the region's code computes it (`leaq 24(,%rdi,4)` rounded up to a
multiple of 8), so that a caller does not have to restate the two bounds. -/
theorem keyBlock_split_round8 (K : BitVec 64) (nPc : Nat) (hle : round8 (24 + 4 * nPc) ≤ 2 ^ 64) :
    memRegion K (round8 (24 + 4 * nPc)) = memRegion K 4 ∗ (memRegion (K + 4#64) 4 ∗
      (memRegion (K + 8#64) 8 ∗ (memRegion (K + 16#64) 4 ∗ (memRegion (K + 20#64) 4 ∗
        memRegion (K + 24#64) (round8 (24 + 4 * nPc) - 24))))) :=
  keyBlock_split K _ (by unfold round8; lia) hle

/-! ## The successor cut's `KeyPart` at `m = 0` -/

theorem keyPart_zero_eq (T : TierI) (x : IArgs T NCA) (K : BitVec 64) (nPc : Nat) :
    KeyPart T x K nPc 0 =
      (K ↦₆₄* [pack x.a.n x.a.us, K + 24#64, pack nPc nPc]) ∗
        memRegion (K + 24#64) (round8 (24 + 4 * nPc) - 24) := by
  unfold KeyPart
  simp only [List.take_zero, List.map_nil, X86WP.Heap.pointsToWords32_nil, emp_sepConj,
    Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]

end ConLecheX86.F2.Prove.F11.Nest.Cont
