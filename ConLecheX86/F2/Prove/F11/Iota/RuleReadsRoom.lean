import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReadsRoom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11

theorem ws_len_le_of_room {rb rl base : BitVec 64} {ws : List (BitVec 64)}
    (hsz : rl.toNat - rb.toNat ≤ 2 ^ 30) (hlo : rb.toNat ≤ base.toNat)
    (hhi : base.toNat + 8 * ws.length ≤ rl.toNat) : ws.length ≤ 2 ^ 27 := by
  omega

/-- The form `PR.regsA` and `ruleReadsC`'s own clause ask for: `2 ^ 27 ≤ 2 ^ 32`, so the same hypotheses give
the contract's bound. -/
theorem ws_len_of_room {rb rl base : BitVec 64} {ws : List (BitVec 64)}
    (hsz : rl.toNat - rb.toNat ≤ 2 ^ 30) (hlo : rb.toNat ≤ base.toNat)
    (hhi : base.toNat + 8 * ws.length ≤ rl.toNat) : ws.length ≤ 2 ^ 32 :=
  Nat.le_trans (ws_len_le_of_room hsz hlo hhi) (Nat.pow_le_pow_right (by omega) (by omega))

end ConLecheX86.F2.Prove.F11.Iota.RuleReadsRoom
