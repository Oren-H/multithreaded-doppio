import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.M4b.Install

open Kraken.X64

namespace ConLecheX86.Prove.F11.Drv.BlockTablesKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.DeclKeepA

/-! ## The monadic steps -/

variable (T : TierI)

macro_rules | `(tactic| dkA_known) => `(tactic| apply BlockReadsDecl.dk_instantiateLiftFast)
macro_rules | `(tactic| dkA_known) => `(tactic| apply BlockReadsDecl.dk_stripPis)

private theorem dk_structPsAt_go_bt (o nP : Nat) :
    ∀ (n k : Nat), DK (@structPsAt.go RState T.I o nP n k) := by
  intro n
  induction n with
  | zero => intro k; unfold structPsAt.go; dkA
  | succ n ih => intro k; unfold structPsAt.go; dkA

theorem dk_structProjPs (nP : Nat) : DK (@structProjPs RState T.I nP) := by
  unfold structProjPs structPsAt
  exact dk_structPsAt_go_bt T _ _ _ _
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structProjPs)

theorem dk_structProjArgP (n : Handle) (j : Nat) : DK (@structProjArgP RState T.I n j) := by
  unfold structProjArgP; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structProjArgP)

theorem dk_structProjBodiesGo (n : Handle) :
    ∀ (k : Nat) (vs : Array Handle) (i : Nat) (h : Handle),
      DK (@structProjBodiesGo RState T.I n vs k i h) := by
  intro k
  induction k with
  | zero => intro vs i h; unfold structProjBodiesGo; dkA
  | succ k ih => intro vs i h; unfold structProjBodiesGo; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structProjBodiesGo)

theorem dk_structProjBodies (n : Handle) (nP nF : Nat) (cty : Handle) :
    DK (@structProjBodies RState T.I n nP nF cty) := by
  unfold structProjBodies
  refine DK.bind (BlockReadsDecl.dk_stripPis T _ _) (fun o => ?_)
  dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structProjBodies)

theorem dk_blockTables (p : BlockShape) : ∀ ms, DK (@blockTables RState T.I p ms) := by
  intro ms
  induction ms with
  | nil => unfold blockTables; dkA
  | cons m rest ih => unfold blockTables; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockTables)

end ConLecheX86.Prove.F11.Drv.BlockTablesKeep
