import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Nest.Contracts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G4T

/-- **The place of class `M`'s constructors' LPS lists**: in the environment's image `E` for an outside class
(`Nest.LpsEnv E`), nothing said for a member class (its lists are the block's). -/
def LocOf (E : ConLecheX86.Prove.Env.EnvImg) (M : TargetMajor) : BitVec 64 → List Handle → Prop :=
  match M.member with
  | some _ => fun _ _ => True
  | none => Nest.LpsEnv E

theorem LocOf_none {E : ConLecheX86.Prove.Env.EnvImg} {M : TargetMajor} (h : M.member = none) :
    LocOf E M = Nest.LpsEnv E := by
  simp only [LocOf, h]

theorem LocOf_some {E : ConLecheX86.Prove.Env.EnvImg} {M : TargetMajor} {i : Nat} (h : M.member = some i) :
    LocOf E M = fun _ _ => True := by
  simp only [LocOf, h]

def msROc [XHost] (E : ConLecheX86.Prove.Env.EnvImg) (a : BitVec 64) : List TargetMajor → SepProp
  | [] => emp
  | M :: ms => TmajRO a M (LocOf E M) ∗ msROc E (a + 64#64) ms

end ConLecheX86.Prove.F11.G4T
