-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The model's parts of the block -/

/-- The block's TYPE formers, constructors and recursors (`blockSplit`; E1: `some` on a decoded BLOCK entry). -/
def parts (block : List CInfoH) :
    List CValH × List (CValH × Nat × Nat) × List (CValH × Nat × Nat × Bool × List RecRuleH) :=
  (blockSplit block).getD ([], [], [])

/-- The flags of TYPE record `m` (`blockFlagRecs`). -/
def tyFlags (block : List CInfoH) (m : Nat) : Option ConLeche.IndFlags := (blockFlagRecs block).getD m none

def presUpTo (block : List CInfoH) (m : Nat) : Bool := ((blockFlagRecs block).take m).all Option.isSome

/-- The word offset (from the BLOCK entry's header word) of REC record `j`: the header, `nT` TYPEs and `nC` CTORs of
4 words, the recursors before of `4 + 2 |rules|`. -/
def recW (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) (nT nC j : Nat) : Nat :=
  1 + 4 * nT + 4 * nC + ((rs.take j).map fun r => 4 + 2 * r.2.2.2.2.length).sum

section Parts

variable {σ : Type} [IndCtx σ]

/-- The result sort: member 0's after `nP + nIdx0` binders, `zeroLevel` when it is no sort. -/
noncomputable def mSort (nP nI0 : Nat) (ty : Handle) : AM σ Handle := do
  match ← stripPis (nP + nI0) ty with
  | some q => do
    match ← view q.2 with
    | .sort s => pure s
    | _ => zeroLevelF2
  | none => zeroLevelF2

/-- The elimination: `elim :: relps` with `relps == lps` and `elim` fresh is the large one, else the small one at
the interned anonymous name. -/
noncomputable def mElim (lps rlps : List Handle) (members : List MemberShape) (recsL : List RecShape) (nP : Nat) (s : Handle)
    (isProp : Bool) : AM σ BlockShape :=
  let large? : Option Handle := match rlps with
    | [] => none
    | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
  match large? with
  | some elim => pure ⟨members, recsL, nP, elim, s, true, isProp, none⟩
  | none => do
    let anon ← internNNodeF2 .anonymous
    pure ⟨members, recsL, nP, anon, s, false, isProp, none⟩

/-- The recursors' shapes (`recsL`). -/
def mRecs (names : List Handle) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) : AM σ (List RecShape) :=
  rs.mapM fun r => do
    let tgt ← recTargetOf names r.2.1 r.1.type
    pure (⟨r.1, r.2.2.1, r.2.1, tgt, r.2.2.2.2, r.2.2.2.1⟩ : RecShape)

/-- `isProp` from `lvlEq?`'s answer. -/
def ipOf : Option Bool → Bool
  | some true => true
  | _ => false

end Parts

end ConLecheX86.F2.Prove.F11.Blk.RbCut
