import ConLecheX86.FlushCone.Cap16.TopValueInv

open Kraken.X64

set_option linter.unusedVariables false

open ConLecheX86.Model
open ConLecheX86.Cap16 (denoteAgree)

namespace ConLecheX86.Prove.Cap16.RecRho

open ConLecheX86.Prove.Cap16

/-! ## The renaming after a run -/

/-- **The renaming after a run**: a word of `hs` goes to its promotion in `hs'`, the first occurrence first.
Every other handle goes to what `rho` gave. -/
def rhoList (rho : Handle → Handle) : List Handle → List Handle → Handle → Handle
  | h :: hs, h' :: hs' => fun u => if u = h then h' else rhoList rho hs hs' u
  | _, _ => rho

theorem rhoList_not_mem (rho : Handle → Handle) :
    ∀ (hs hs' : List Handle) (u : Handle), u ∉ hs → rhoList rho hs hs' u = rho u
  | [], _, u, _ => rfl
  | _ :: _, [], u, _ => rfl
  | h :: hs, h' :: hs', u, hu => by
    have h1 : u ≠ h := fun e => hu (by rw [e]; exact List.mem_cons_self)
    have h2 : u ∉ hs := fun e => hu (List.mem_cons_of_mem _ e)
    show (if u = h then h' else rhoList rho hs hs' u) = rho u
    rw [if_neg h1]
    exact rhoList_not_mem rho hs hs' u h2

theorem rhoList_mem (rho : Handle → Handle) :
    ∀ (hs hs' : List Handle) (u : Handle), hs.length = hs'.length → u ∈ hs →
      (u, rhoList rho hs hs' u) ∈ hs.zip hs'
  | [], _, u, _, hu => by simp at hu
  | _ :: _, [], u, hl, _ => by simp at hl
  | h :: hs, h' :: hs', u, hl, hu => by
    by_cases e : u = h
    · subst e
      show (u, (if u = u then h' else rhoList rho hs hs' u)) ∈ (u, h') :: hs.zip hs'
      rw [if_pos rfl]; exact List.mem_cons_self
    · have hu' : u ∈ hs := by
        rcases List.mem_cons.mp hu with e' | e'
        · exact absurd e' e
        · exact e'
      have ih := rhoList_mem rho hs hs' u (by simpa using hl) hu'
      show (u, (if u = h then h' else rhoList rho hs hs' u)) ∈ (h, h') :: hs.zip hs'
      rw [if_neg e]
      exact List.mem_cons_of_mem _ ih

/-! ## What a run does to the store -/

section Run

variable [XHost] {sb : Nat} {src : Store}

end Run

/-! ## A run that is two runs -/

/-- The handle words of the rules, two per rule. -/
theorem length_ruleHs : ∀ rs : List Rule, (ruleHs rs).length = 2 * rs.length
  | [] => rfl
  | r :: rs => by
    have ih := length_ruleHs rs
    simp only [ruleHs, List.flatMap_cons, List.length_append, Rule.hs, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem split_run {g : Handle → Handle} {rs rs' : List Rule} {fh fh' : List Handle}
    (h : (ruleHs rs ++ fh).map g = ruleHs rs' ++ fh') (hn : rs'.length = rs.length) :
    ruleHs rs' = (ruleHs rs).map g ∧ fh' = fh.map g := by
  rw [List.map_append] at h
  have hl : ((ruleHs rs).map g).length = (ruleHs rs').length := by
    rw [List.length_map, length_ruleHs, length_ruleHs, hn]
  obtain ⟨a, b⟩ := List.append_inj h hl
  exact ⟨a.symm, b.symm⟩

end ConLecheX86.Prove.Cap16.RecRho
