import ConLecheX86.FlushCone.Cap16.TopValueInv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Cap16 (denoteAgree)

namespace ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top
open ConLecheX86.Prove.Cap16.TopValue (rhoAfter rho_keep renOK_step)

variable [X86WP.XHost]

/-- **The renaming after a run**: the words in turn, each one's promotion over the renaming before it. -/
def rhoList : (Handle → Handle) → List Handle → List Handle → Handle → Handle
  | ρ, h :: hs, h' :: hs' => rhoList (rhoAfter ρ h h') hs hs'
  | ρ, _, _ => ρ

@[simp] theorem rhoList_nil (ρ : Handle → Handle) (L' : List Handle) : rhoList ρ [] L' = ρ := by
  cases L' <;> rfl

theorem rhoList_cons (ρ : Handle → Handle) (h h' : Handle) (hs hs' : List Handle) :
    rhoList ρ (h :: hs) (h' :: hs') = rhoList (rhoAfter ρ h h') hs hs' := rfl

theorem map_rhoList {ρ' : Handle → Handle} {L L' : List Handle} (hlen : L.length = L'.length)
    (hi : ∀ i (hi : i < L.length) (hi' : i < L'.length), ρ' L[i] = L'[i]) : L.map ρ' = L' := by
  apply List.ext_getElem (by simpa using hlen)
  intro i h1 h2
  simp only [List.getElem_map]
  exact hi i (by simpa using h1) h2

end ConLecheX86.Prove.Cap16.TopCrec
