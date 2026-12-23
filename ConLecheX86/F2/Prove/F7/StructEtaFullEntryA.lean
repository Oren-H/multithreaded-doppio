import ConLecheX86.F2.Prove.F7.StructEtaFullFront
import ConLecheX86.F2.Prove.F7.StructEtaFullSuffix
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.StructEtaFullCounts
open ConLecheX86.F2.Prove.F7.StructEtaFullSuffix

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

section Entry
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `lea` with the base in a register whose value is known. -/
theorem leab {r : BitVec 64} {b : BitVec 64} (hr : r = b) (v : BitVec 64) (p : Nat) (hv : v.toNat = p)
    (hp : p < 2 ^ 32) (hb : b.toNat + 8 * p < 2 ^ 64) : r + v * 8#64 = b + BitVec.ofNat 64 (8 * p) := by
  have := b.isLt
  apply BitVec.eq_of_toNat_eq
  rw [hr, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hv, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Entry

end ConLecheX86.F2.Prove.F7.StructEtaFull
