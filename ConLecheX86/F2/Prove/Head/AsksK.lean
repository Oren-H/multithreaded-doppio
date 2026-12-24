import ConLecheX86.F2.Prove.Head.AskGet
import ConLecheX86.F2.Prove.Head.Note
import ConLecheX86.F2.Models.Head.AskOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Head

def asksUnfoldC (V : KView) [XHost] (nu : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := ConLecheX86.Prove.F7.Whnf.eRegs, res := ConLecheX86.Prove.F7.resOH, need := nu } (fun h fe _ => asks (M3c.unfoldDefinitionHF2 fe h)) ConLecheX86.Prove.F7.fuelTop

def asksGetK (V : KView) [XHost] (wm : WMem V) (ng : Nat) : Contract (KArgs V Handle) :=
  rmCQ V { regs := ConLecheX86.Prove.F7.Whnf.getRegs, res := ConLecheX86.Prove.F7.resOH, need := ng } (fun _ _ _ _ => True)
    (fun _ σ x φ v σ' x' φ' => (v = none → σ' = σ ∧ x' = x) ∧ (v ≠ none → σ' = σ.asked ∧ wm.gen x'.kept = wm.gen x.kept ∧ wm.walk x'.kept = wm.walk x.kept) ∧ φ' = φ)
    (fun h fe e => askGot (probeU fe e .whnf h)) ConLecheX86.Prove.F7.fuelTop

theorem askGot_probe {eager : Bool} {fe : EnvV} {sl : Model.Slot} {k : Handle} {o : Option Handle} {σ σ' : RState} (h : askGot (probeU fe eager sl k) σ = .ok (o, σ')) :
    probeU fe eager sl k σ = .ok (o, σ) := by
  unfold askGot at h
  obtain ⟨a, σ₁, h1, h2⟩ := RM.bind_ok.mp h
  have e1 : σ₁ = σ := by rw [probeU_run] at h1; cases h1; rfl
  subst e1
  cases a with
  | none => cases h2; exact h1
  | some a => cases h2; exact h1

end ConLecheX86.F2.Prove.Head
