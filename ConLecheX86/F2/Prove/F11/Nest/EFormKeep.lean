import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.TierKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

section Forms

variable (T : TierI) [XHost]

/-- **A function that meets `ibKW` meets `ibEC` with the environment keep as its exit fact.** The posts are the
same formula - `ibKW`'s keep IS the `xpost` - and the pre differs only by `ibWC`'s empty written cells. -/
theorem ibEC_of_ibKW {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {d : Nat} {f : Int64}
    (h : (ibKW T sig m (fun _ => True)).Meets d f) :
    (ibEC T sig m (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, ⟨hargs.1, trivial⟩, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · dsimp only [ibEC, ibKW, ibWC, ibC]
    simp only [sepConj_emp]
    first
      | exact entails_refl _
      | xent
  · dsimp only [ibEC, ibKW, ibWC, ibC]
    simp only [sepConj_emp]
    first
      | exact entails_refl _
      | xent

end Forms

end ConLecheX86.F2.Prove.F11
