import ConLecheX86.Prove.F9.FlushInstComp
import ConLecheX86.M1.CapPromoteStmt
import ConLecheX86.M2.FlushEnv

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.F9.FlushInst

def D5Env : Prop :=
  ∀ (E : EnvT) (st st' : Store) (Z P : Nat) (rho : Handle → Handle) (roots : Handle → Prop),
    (∀ c ∈ E.consts.toList, ∀ x ∈ c.hs, roots x) →
    (∀ t ∈ E.tables.toList, ∀ x ∈ t.hs, roots x) →
    ConLecheX86.Cap16.capPromote_denote st st' Z st'.top rho roots →
    ConLecheX86.Link.Kept.DecKept st st' (fun h => decide (h < P)) →
    (∀ r, roots r → r < Z → r < P) →
    ∀ env, E.decode st = some env → (E.mapH rho).decode st' = some env

end ConLecheX86.Prove.F9.FlushInst
