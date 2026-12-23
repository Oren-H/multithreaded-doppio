import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.Prove.F9.Halves
import X86WP.Heap.LendContract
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
open Kraken.X64.Stack Kraken.X64.SysV
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest

/-! ## The rule -/

/-! ## The records of the cycle, lent from the writable cells the function wrote -/

section Records

variable [XHost]

end Records

/-! ## `ib_nest_cont_key` with the KEY handed in writable -/

section Call

variable [XHost] (T : TierI)

end Call

section InstCall

variable [XHost] (T : TierI)

/-- `move_in` with one `∗`-factor fewer: `itSig.xcells` has `NctxFix` where `nkSig.xcells` has `NctxFix ∗ ProgRO`. -/
theorem move_in2 (Key A B C N M : SepProp) :
    Key ∗ (A ∗ (B ∗ (C ∗ (N ∗ M)))) = A ∗ (B ∗ (C ∗ ((N ∗ Key) ∗ M))) := by
  simp only [sepConj_assoc]
  rw [sepConj_left_comm Key A, sepConj_left_comm Key B, sepConj_left_comm Key C,
    sepConj_left_comm Key N]

end InstCall

end ConLecheX86.F2.Prove.F11.Nest
