import ConLecheX86.FlushCone.Cap16.PartEnvFacts
import ConLecheX86.Prove.Env.Laid

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvRep kindOf u32At ListAt FireAt RuleAt KindAt CRecOK crecSize)

namespace ConLecheX86.Prove.Cap16.EnvFacts

open ConLecheX86.Prove.Cap16 (FireLive FireAtW)
open ConLecheX86.Prove.Cap16.EnvFrame (rulesExtent fireBase fireLv firePin fireExtent FireWalked)

def FireNamedW (ws : List (BitVec 64)) (o : Nat) : Prop :=
  kindOf ws o = 6 → FireWalked ws o →
    ¬ (fld (ws.getD (fireBase ws o) 0) 0 8 = 1 ∨ fld (ws.getD (fireBase ws o) 0) 0 8 = 2) ∨
    (∃ i, i < (rulesExtent ws o).2 / 2 ∧
      fld (ws.getD ((rulesExtent ws o).1 + 2 * i + 1) 0) 32 32 = fireBase ws o) ∨
    (rulesExtent ws o).2 = 0

def FireDeadW (ws : List (BitVec 64)) (st : Store) (o : Nat) : Prop :=
  kindOf ws o = 6 → FireWalked ws o → (rulesExtent ws o).2 = 0 →
    ((fld (ws.getD (fireBase ws o) 0) 0 8 = 1 ∨ fld (ws.getD (fireBase ws o) 0) 0 8 = 2) →
      ∀ i : Nat, i < fireLv ws o →
        u32At ws (fireBase ws o + 1) i < st.top ∧
          (st.node? (u32At ws (fireBase ws o + 1) i)).isSome = true) ∧
    (fld (ws.getD (fireBase ws o) 0) 0 8 = 1 →
      ∀ i : Nat, i < u32At ws (firePin ws o) 0 →
        u32At ws (firePin ws o) (i + 1) < st.top ∧
          (st.node? (u32At ws (firePin ws o) (i + 1))).isSome = true)

/-- A handle of a rule's fire is a handle of the REC record. -/
theorem mem_hs_of_fire {v : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {rl : RecRuleH}
    (hr : rl ∈ rules) {u : Handle} (hu : u ∈ RecRuleFireH.hs rl.fire) :
    u ∈ CInfoH.hs (.recInfo v mI rP isK rules) := by
  simp only [CInfoH.hs, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨rl, hr, by
    simp only [RecRuleH.hs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)⟩)

theorem fireNamedW_of_laid {ws : List (BitVec 64)} {o : Nat}
    (h : ConLecheX86.Prove.Env.Laid.FireNamed ws o) : FireNamedW ws o := h

end ConLecheX86.Prove.Cap16.EnvFacts
