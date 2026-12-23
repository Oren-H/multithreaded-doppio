import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

section App

variable [XHost] (T : TierI)

/-- A scaled index as a number, when it fits. -/
theorem ap_ix4 (a idx : BitVec 64) (h : a.toNat + 4 * idx.toNat < 2 ^ 64) :
    (a + idx * 4#64).toNat = a.toNat + 4 * idx.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show idx.toNat * 4 < 2 ^ 64 by omega)]; omega

/-- The list `l.drop i` at an index inside it. -/
theorem ap_drop_cons {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]

/-- Owned bytes of `4 n` are `n` u32 cells, as an equation. -/
theorem ap_region_eq (a : BitVec 64) (n : Nat) (hb : 4 * n ≤ 2 ^ 64) :
    memRegion a (4 * n) = ∃∗ vs : List (BitVec 32), ⌜vs.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a vs := by
  refine SepProp.Entails.antisymm (IbTargetMajorOf.region_ibl a n hb) ?_
  refine Entails.sepExists_elim fun vs => Entails.pure_left fun hl => ?_
  subst hl; exact IbTargetMajorOf.ibl_region a vs hb

end App

end ConLecheX86.F2.Prove.F11.G4T.K53
