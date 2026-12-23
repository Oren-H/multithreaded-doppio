import ConLecheX86.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.ExtKeep.Replace
import ConLecheX86.F2.Prove.F11.ExtKeep.Shared
import ConLecheX86.F2.Prove.F11.ExtKeep.DK
import ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
namespace ConLecheX86.F2.Prove.F11.ExtKeep.PosWalk
open_if_ns ConLecheX86.Prove.F11.ExtKeep.PosWalk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Shared
open ConLecheX86.Prove.F11.ExtKeep.Replace

variable (T : TierI)

/-- **`piDomsOcc` keeps the words**: by recursion on the binder count; the tag read, the binder view and the
occurrence walk. -/
theorem dkx_piDomsOcc (names : List Handle) (lo hi : Nat) :
    ∀ (n : Nat) (e : Handle), DKX (@piDomsOcc RState T.I names lo hi n e) := by
  intro n
  induction n with
  | zero => intro e; unfold piDomsOcc; dkY
  | succ n ih => intro e; unfold piDomsOcc; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_piDomsOcc)

/-- **`nestRootCanon` keeps the words**, given the same for `nestCanonCrest`. -/
theorem dkx_nestRootCanon
    (h_canon : ∀ names us n cty, DKX (@nestCanonCrestF2 RState T.I names us n cty))
    (ctx : NestCtx) (cv : CValH) : DKX (@nestRootCanonF2 RState T.I ctx cv) := by
  unfold nestRootCanonF2; dkY

/-- **`nestUniformOk` keeps the words**, given the same for `nestCanonCrest`. -/
theorem dkx_nestUniformOk
    (h_canon : ∀ names us n cty, DKX (@nestCanonCrestF2 RState T.I names us n cty))
    (ctx : NestCtx) (cv : CValH) : DKX (@nestUniformOkF2 RState T.I ctx cv) := by
  have hrc := dkx_nestRootCanon T h_canon
  unfold nestUniformOkF2; dkY

/-- **`nestUniform` keeps the words**, given the same for `nestCanonCrest`: by recursion on the members. -/
theorem dkx_nestUniform
    (h_canon : ∀ names us n cty, DKX (@nestCanonCrestF2 RState T.I names us n cty))
    (ctx : NestCtx) : ∀ css : List (List (CValH × Nat)), DKX (@nestUniformF2 RState T.I ctx css) := by
  intro css
  induction css with
  | nil => (first | rw [@nestUniformF2.eq_1 RState T.I] | rw [@nestUniformF2.eq_2 RState T.I]); exact DKX.pure _
  | cons cs css ih =>
    (first | rw [@nestUniformF2.eq_1 RState T.I] | rw [@nestUniformF2.eq_2 RState T.I])
    refine DKX.bind (dkx_allMPos (fun c => dkx_nestUniformOk T h_canon ctx c.1) cs) fun b => ?_
    split
    · exact ih
    · exact DKX.fail _

/-- **`nestRoot` keeps the words**, given the same for `nestCtors`: by recursion on the members. -/
theorem dkx_nestRoot
    (h_ctors : ∀ mode fe ctx root fuel prog hi us ds names holes cs ns outs,
      DKX (@nestCtorsF2 RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs))
    (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle) :
    ∀ (css : List (List (CValH × Nat))) (ns : NestState)
      (outs : List (List (List NestFieldKind × Handle))),
      DKX (@nestRootF2 RState T.I mode fe ctx holes css ns outs) := by
  intro css
  induction css with
  | nil => intro ns outs; (first | rw [@nestRootF2.eq_1 RState T.I] | rw [@nestRootF2.eq_2 RState T.I]); exact DKX.pure _
  | cons cs css ih => intro ns outs; (first | rw [@nestRootF2.eq_1 RState T.I] | rw [@nestRootF2.eq_2 RState T.I]); dkY

/-- **`checkAbsCtorSorts` keeps the words**, with the tier's law: by recursion on the constructors. -/
theorem dkx_checkAbsCtorSorts (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (ctx : NestCtx) (isProp : Bool) :
    ∀ (cs : List (CValH × Nat)) (os : List (List NestFieldKind × Handle)),
      DKX (@checkAbsCtorSortsF2 RState T.I mode fe ctx isProp cs os) := by
  intro cs
  induction cs with
  | nil => intro os; unfold checkAbsCtorSortsF2; exact DKX.pure _
  | cons c cs ih =>
    intro os
    cases os with
    | nil => unfold checkAbsCtorSortsF2; exact DKX.pure _
    | cons o os => unfold checkAbsCtorSortsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkAbsCtorSorts)

/-- **`checkAbsCtorSortsAll` keeps the words**, with the tier's law: by recursion on the members. -/
theorem dkx_checkAbsCtorSortsAll (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (ctx : NestCtx) (isProp : Bool) :
    ∀ (css : List (List (CValH × Nat))) (oss : List (List (List NestFieldKind × Handle))),
      DKX (@checkAbsCtorSortsAllF2 RState T.I mode fe ctx isProp css oss) := by
  intro css
  induction css with
  | nil => intro oss; unfold checkAbsCtorSortsAllF2; exact DKX.pure _
  | cons cs css ih =>
    intro oss
    cases oss with
    | nil => unfold checkAbsCtorSortsAllF2; exact DKX.pure _
    | cons os oss => unfold checkAbsCtorSortsAllF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkAbsCtorSortsAll)

end ConLecheX86.F2.Prove.F11.ExtKeep.PosWalk
