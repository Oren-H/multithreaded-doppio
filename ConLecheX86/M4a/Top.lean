-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLeche.Kernel.CheckDecl
public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Prepare
public import ConLecheX86.M3k.Model
public import ConLecheX86.M4a.Exit

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The four answers of the checker, with the interface's codes:
0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM. -/
inductive Answer where
  | accept
  | reject
  | decline
  | noClaim
  deriving DecidableEq, Repr, Inhabited

/-- The interface code of an answer. -/
def Answer.code : Answer → UInt64
  | .accept => 0
  | .reject => 1
  | .decline => 2
  | .noClaim => 3

/-- The answer of an exit. Never `accept`. -/
def Answer.ofExit : Exit → Answer
  | .reject => .reject
  | .decline => .decline
  | .exhausted => .noClaim

/-- The working model's monad: a state, and a non-local exit. -/
abbrev WM (σ : Type) := StateT σ (Except Exit)

structure Parts where
  St : Type
  Rec : Type
  front : ByteArray → ByteArray → Except Exit (St × List Rec)
  basisOk : St → Rec → Option Bool
  gateBefore : Rec → WM St Unit
  kind : Rec → WM St Unit
  gateAfter : St → Rec → Option Exit
  factsOk : St → St → Rec → Bool

variable (P : Parts)

def declStep (r : P.Rec) : WM P.St Unit := fun σ =>
  match P.gateBefore r σ with
  | .error e => .error e
  | .ok ((), σ₁) =>
    match P.kind r σ₁ with
    | .error e => .error e
    | .ok ((), σ') =>
      match P.gateAfter σ' r with
      | some e => .error e
      | none =>
        match P.basisOk σ₁ r with
        | none => .error .exhausted
        | some false => .error .reject
        | some true =>
          if P.factsOk σ₁ σ' r then .ok ((), σ') else .error .exhausted

/-- **An accepted record step, inverted**: both gates, the kind's checks, the reserved names and the facts passed. -/
theorem declStep_inv {P : Parts} {r : P.Rec} {σ σ' : P.St} (h : declStep P r σ = .ok ((), σ')) :
    ∃ σ₁, P.gateBefore r σ = .ok ((), σ₁) ∧ P.kind r σ₁ = .ok ((), σ') ∧ P.gateAfter σ' r = none ∧
      P.basisOk σ₁ r = some true ∧ P.factsOk σ₁ σ' r = true := by
  unfold declStep at h
  split at h
  · exact nomatch h
  · next σ₁ hg =>
    split at h
    · exact nomatch h
    · next σ₂ hk =>
      split at h
      · exact nomatch h
      · next ha =>
        split at h
        · exact nomatch h
        · exact nomatch h
        · next hb =>
          split at h
          · next hf =>
            obtain rfl : σ₂ = σ' := (Prod.mk.inj (Except.ok.inj h)).2
            exact ⟨σ₁, hg, hk, ha, hb, hf⟩
          · exact nomatch h

/-- **A record step accepts when its five checks pass.** -/
theorem declStep_of {P : Parts} {r : P.Rec} {σ σ₁ σ' : P.St} (hg : P.gateBefore r σ = .ok ((), σ₁))
    (hk : P.kind r σ₁ = .ok ((), σ')) (ha : P.gateAfter σ' r = none) (hb : P.basisOk σ₁ r = some true)
    (hf : P.factsOk σ₁ σ' r = true) : declStep P r σ = .ok ((), σ') := by
  simp only [declStep, hg, hk, ha, hb, hf, ↓reduceIte]

/-- **The declaration fold**: every record in order, on one state. -/
def fold : List P.Rec → WM P.St Unit
  | [] => fun σ => .ok ((), σ)
  | r :: rs => fun σ =>
    match declStep P r σ with
    | .ok ((), σ₁) => fold rs σ₁
    | .error e => .error e

/-- **The working model's checker, over its parts**: the front, then the fold; the answer. -/
def checkWith (b pb : ByteArray) : Answer :=
  match P.front b pb with
  | .error e => .ofExit e
  | .ok (σ, rs) =>
    match fold P rs σ with
    | .ok _ => .accept
    | .error e => .ofExit e

/-- No exit is classed as an accept. -/
theorem Answer.ofExit_ne_accept (e : Exit) : Answer.ofExit e ≠ .accept := by
  cases e <;> simp [Answer.ofExit]

end ConLecheX86.Model
