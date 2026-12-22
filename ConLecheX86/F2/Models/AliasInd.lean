module

public import ConLecheX86.F2.Models.AliasMk
public import ConLecheX86.M4b.StructParts

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

/-- `Ind.intern` with the store step through the alias. -/
def internMk (v : Node) : AM σ Handle := do
  match (← getStore).internMk v with
  | some (h, st') => setStore st'; pure h
  | none => fail (.native "arena: store full")

@[inline] def internLsNodeMk (us : List Handle) : AM σ Handle := internMk (.ls us)
@[inline] def internSMk (x : String) : AM σ Handle := internMk (.s x)

def paramLevelsMk (lps : List Handle) : AM σ Handle := do
  internLsNodeMk (← paramLevels.go lps)

/-- The maker form of `pinEmptyLevels`. -/
def pinEmptyLevelsMk : AM σ Handle := internLsNodeMk []

end ConLecheX86.Model.Ind
