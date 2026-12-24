-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Head.Machine
public import ConLecheX86.M3a.Iota

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Model

/-- The factor of the places. -/
def rkMul : BitVec 64 := 18446744072069020081#64

/-- The key of the recursor's node `r` and the constructor's name `c`; `c = 0` for the node alone. -/
def rkKey (r c : Nat) : Nat := r + c * 2 ^ 32

/-- The place of a key. -/
def rkPlace (x : Nat) : Nat := (BitVec.ofNat 64 x * rkMul).toNat / 2 ^ 48

theorem rkPlace_lt (x : Nat) : rkPlace x < 65536 := by unfold rkPlace; have := (BitVec.ofNat 64 x * rkMul).isLt; omega

/-- **Is the rule of `r` for the constructor `c` over `n` arguments kept?** Its body and its number of fields. -/
def rkRule (σ : RState) (r c n : Nat) : Option (Handle × Nat) :=
  match σ.hm.rk.get? (rkPlace (rkKey r c)) with
  | some (.rule r' c' b nf na) => if r' = r ∧ c' = c ∧ na = n then some (b, nf) else none
  | _ => none

/-- **Is it kept that the major of `r` is made ready by its head normal form alone?** -/
def rkShort (σ : RState) (r : Nat) : Bool :=
  match σ.hm.rk.get? (rkPlace (rkKey r 0)) with
  | some (.short r') => decide (r' = r)
  | _ => false

/-- The state with an entry written. -/
def rkSet (σ : RState) (x : Nat) (e : RkSlot) : RState := { σ with hm := { σ.hm with rk := σ.hm.rk.insert (rkPlace x) e } }

/-- An entry written. -/
def rkPut (x : Nat) (e : RkSlot) : RM Unit := modify fun σ => rkSet σ x e

theorem rkRule_some {σ : RState} {r c n : Nat} {b : Handle} {nf : Nat} (h : rkRule σ r c n = some (b, nf)) :
    σ.hm.rk.get? (rkPlace (rkKey r c)) = some (.rule r c b nf n) := by
  unfold rkRule at h
  split at h
  · rename_i r' c' b' nf' na' hg
    split at h
    · rename_i he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases h; exact hg
    · cases h
  · cases h

theorem rkShort_true {σ : RState} {r : Nat} (h : rkShort σ r = true) : σ.hm.rk.get? (rkPlace (rkKey r 0)) = some (.short r) := by
  unfold rkShort at h
  split at h
  · rename_i r' hg
    rw [of_decide_eq_true h] at hg; exact hg
  · cases h

/-- What stands at the head of a term, read by the names' links: a constructor with its levels and its record, a name without a link, anything else. -/
inductive HeadK where
  | ctor (cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle)
  | far
  | other

def headK (fe : EnvV) (st : Store) (m : Handle) : HeadK :=
  match Red.appFnS st m with
  | none => .other
  | some h =>
    match st.viewE? h with
    | some (.const cj usj) =>
      match fe.base.findH st cj with
      | some (.ctorInfo cvj nP nF ind) => .ctor cj usj cvj nP nF ind
      | some _ => .other
      | none => .far
    | _ => .other

/-- The number of a term's arguments. -/
def numA (st : Store) (m : Handle) : Nat := (Red.numArgsS st m 0).getD 0

/-- The levels of a constant's node. -/
def nodeLs (st : Store) (r : Handle) : Handle :=
  match st.viewE? r with
  | some (.const _ us) => us
  | _ => 0

/-- **The tests before the short way**, read by the names' links. -/
def shortOK (fe : EnvV) (st : Store) (isK : Bool) (rules : List RecRuleH) : Bool :=
  !isK && decide (2 ≤ rules.length) &&
    match rules with
    | [] => false
    | rl :: _ =>
      match fe.base.findH st rl.ctor with
      | some (.ctorInfo _ _ _ T) =>
        match fe.base.findH st T with
        | some (.indInfo _ caps) => caps.neverZero
        | _ => false
      | _ => false

end ConLecheX86.Link.Head
