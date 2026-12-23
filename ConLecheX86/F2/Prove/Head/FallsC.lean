import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.Head.Cuts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.F2.Prove.Head

theorem wmMeas_eq (st : Store) (φ : Nat) (l : Lab) (s : MS) : wmMeas st φ l s = wmMeas' st φ l s := by cases l <;> rfl

/-- **The measure falls at every step.** -/
theorem stepFalls {L : Lim2} {P : WmP} (hF : FnsFall P) (hk : StepKeeps L P) : StepFalls L P := by
  intro l l' s s' σ σ' φ φ' hs hwf hT h hx hwf' hl hφ hp
  rw [wmMeas_eq, wmMeas_eq]
  exact falls_stepF2 L hF hs hwf hT h (hk.safe hs hwf hT h hx hwf' hl) hφ hp

theorem frFalls {L : Lim2} {P : WmP} {st : Store} {s s' : MS} {l' : Lab} {σ σ' : RState} {φ φ' : Nat} {r : Option Handle} (hs : Safe P st .frHand s)
    (h : rFrResF2 L P s r σ = .ok ((l', s'), σ')) (hs' : Safe P σ'.store l' s') (hφ : φ' ≤ φ) :
    wmMeas σ'.store φ' l' s' + 1 < wmMeas st φ .frHand s := by
  rw [wmMeas_eq, wmMeas_eq]
  exact falls_frResF2 L hs h hs' hφ

end ConLecheX86.F2.Prove.Head
