import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.M4b.Install
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.ArmsAxioms
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.BelowKeep.Blk.InstallDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.BlockDelta
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.Prove.F11.BelowKeep.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Prove.F11.BelowKeep.IndRoute2
import ConLecheX86.Prove.F11.BelowKeep.Infer
import ConLecheX86.Prove.F11.BelowKeep.Iota
import ConLecheX86.Prove.F11.BelowKeep.IotaRead
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.M3a
import ConLecheX86.Prove.F11.BelowKeep.M3aShared
import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.NestLiveClosed
import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.BelowKeep.PropPW
import ConLecheX86.Prove.F11.BelowKeep.QuotAt
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin
import ConLecheX86.Prove.F11.BelowKeep.QuotAtWalk
import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open Kraken.X64

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.BlockTablesKeep
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Blk.InstKeep
open ConLecheX86.Prove.F11.BelowKeep.IndRoute
open ConLecheX86.Prove.F11.BelowKeep.Bodies
open ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Defeq
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.IotaRead
open ConLecheX86.Prove.F11.BelowKeep.Levels
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
open ConLecheX86.Prove.F11.BelowKeep.NestLiveC
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.PosWalk
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.QuotAtX
open ConLecheX86.Prove.F11.BelowKeep.PinnedX
open ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.Shared
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep.DKA

/-! ## The monadic steps -/

variable (T : TierI)

macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_instantiateLiftFast)
macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_stripPis)

private theorem dkx_structPsAt_go_bt (o nP : Nat) :
    ∀ (n k : Nat), DKX (@structPsAt.go RState T.I o nP n k) := by
  intro n
  induction n with
  | zero => intro k; unfold structPsAt.go; dkY
  | succ n ih => intro k; unfold structPsAt.go; dkY

theorem dkx_structProjPs (nP : Nat) : DKX (@structProjPs RState T.I nP) := by
  unfold structProjPs structPsAt
  exact dkx_structPsAt_go_bt T _ _ _ _
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structProjPs)

theorem dkx_structProjArgP (n : Handle) (j : Nat) : DKX (@structProjArgP RState T.I n j) := by
  unfold structProjArgP; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structProjArgP)

theorem dkx_structProjBodiesGo (n : Handle) :
    ∀ (k : Nat) (vs : Array Handle) (i : Nat) (h : Handle),
      DKX (@structProjBodiesGo RState T.I n vs k i h) := by
  intro k
  induction k with
  | zero => intro vs i h; unfold structProjBodiesGo; dkY
  | succ k ih => intro vs i h; unfold structProjBodiesGo; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structProjBodiesGo)

theorem dkx_structProjBodies (n : Handle) (nP nF : Nat) (cty : Handle) :
    DKX (@structProjBodies RState T.I n nP nF cty) := by
  unfold structProjBodies
  refine DKX.bind (ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_stripPis T _ _) (fun o => ?_)
  dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structProjBodies)

theorem dkx_blockTables (p : BlockShape) : ∀ ms, DKX (@blockTables RState T.I p ms) := by
  intro ms
  induction ms with
  | nil => unfold blockTables; dkY
  | cons m rest ih => unfold blockTables; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockTables)

end ConLecheX86.Prove.F11.BelowKeep.Drv.BlockTablesKeep
