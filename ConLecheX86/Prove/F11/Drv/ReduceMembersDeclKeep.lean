import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.M4b.BlockTail

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepRM

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

variable (T : TierI)

theorem dk_isDefEqCore (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (a b : Handle) : DK (@Ind.isDefEqCore RState T.I mode fe fuel d a b) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).defeq d a b σ = .ok (v, σ') := by
    rw [← T.defeq_eq]; exact h
  exact (hT.1 fe fuelTop false).2.1 d a b σ v σ' h'
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_isDefEqCore)

/-- **The families declined at a definition** are seven pinned names,
and a name intern touches `nodes` only. -/
theorem dk_declinedAtDefinition : DK (@declinedAtDefinition RState T.I) := by
  unfold declinedAtDefinition pinStringOfByteArray pinListNil pinListCons pinByteArrayMk pinArrayMk pinUInt8OfNat
  dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_declinedAtDefinition)

/-- **One member's reduction declares nothing**: the former's `whnf` telescope, the tier's constant check and
the knot's `defeq`, each by its own lemma; the two failures pass the state on untouched. -/
theorem dk_reduceMember (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (ms : MemberShape)
    (nP : Nat) : DK (@reduceMember RState T.I mode fe ms nP) := by
  unfold reduceMember
  dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_reduceMember)

theorem dk_reduceMembers (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) :
    ∀ ms : List MemberShape, DK (@reduceMembers RState T.I mode fe nP ms) := by
  intro ms
  induction ms with
  | nil => unfold reduceMembers; dkA
  | cons m rest ih => unfold reduceMembers flushCaches; dkA

/-- **The row's clause in the shape a caller reads it**: an accepting run of `reduceMembers` leaves the
declaration words as it found them, so a caller holding `Fresh` before the call has it after. -/
theorem reduce_members_decl (hT : KeepsFlags T) {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat}
    {ms : List MemberShape} {σ σ' : RState} {v : List MemberShape}
    (h : @reduceMembers RState T.I mode fe nP ms σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_reduceMembers T hT mode fe nP ms σ v σ' h

end ConLecheX86.Prove.F11.Drv.DeclKeepRM
