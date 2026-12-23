-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G4.P2
open ConLecheX86.Prove.F11.G4.P2 (IhA MajA MotA ihSig majSig motSig)
open ConLecheX86.F2.Prove.F11 (TierI IArgs ibC)

section Models
variable {σ : Type} [IndCtx σ]

noncomputable def majorAfter (g : ClassGen) (ci : TargetMajor) (c d : Nat) : AM σ (Option (List Handle × Handle)) := do
  let fty ← exprGetDF2 g.formerTys c
  match ← instPisWithF2 ci.ds fty with
  | none => pure none
  | some ty =>
    match ← openPisAtFvarsFF2 ci.nIdx ty d with
    | none => pure none
    | some (ifs, _) => do
      let hd ← internEF2 (.const ci.ind ci.lvls)
      let maj ← mkAppNF2 hd (ci.ds ++ ifs)
      pure (some (ifs, maj))

theorem major_eq (g : ClassGen) (c d : Nat) :
    (g.majorF2 c d : AM σ _) = (do let ci ← targetMajorAtF2 g.cls c; majorAfter g ci c d) := rfl

end Models

variable [XHost] (T : TierI)

/-- **The contract of `ib_gen_ih_parts`**: `g.ihPartsF2 t tele w d` at `T.I`. -/
def ihPartsIC (nd : Nat) : Contract (IArgs T IhA) :=
  ibC T (ihSig nd) (fun x _ => @ClassGen.ihPartsF2 RState T.I x.g x.t x.tele x.w x.d)

/-- **The contract of `ib_gen_major`**: `majorAfter g M c d` at `T.I`. -/
noncomputable def majorIC (nd : Nat) : Contract (IArgs T MajA) :=
  ibC T (majSig nd) (fun x _ => @majorAfter RState T.I x.g x.M x.c x.d)

/-- **The contract of `ib_gen_motive_ty`**: `g.motiveTyF2 c d` at `T.I`. -/
def motiveTyIC (nd : Nat) : Contract (IArgs T MotA) :=
  ibC T (motSig nd) (fun x _ => @ClassGen.motiveTyF2 RState T.I x.g x.c x.d)

end ConLecheX86.F2.Prove.F11.G4.P2
