import ConLecheX86.F2.Prove.Head.KForm
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.EnvKView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- **`kr_x_get` in the knot form, with the state, the image and the units unchanged.** -/
def getQC (V : KView) [XHost] (probeW : EnvV → Bool → Handle → RM (Option Handle)) (ng : Nat) : Contract (KArgs V Handle) :=
  rmCQ V { regs := ConLecheX86.Prove.F7.Whnf.getRegs, res := ConLecheX86.Prove.F7.resOH, need := ng } (fun _ _ _ _ => True)
    (fun _ σ x φ _ σ' x' φ' => σ' = σ ∧ x' = x ∧ φ' = φ) (fun h fe e => probeW fe e h) ConLecheX86.Prove.F7.fuelTop

def wantQC (V : KView) [XHost] (ng : Nat) : Contract (KArgs V Handle) :=
  rmCQ V { regs := fun σ h t => t.regs.rdi.toBitVec.toNat = h ∧ t.regs.rsi.toBitVec.toNat = 4 ∧ ConLecheX86.Prove.F7.LiveE σ.store h,
           res := fun (o : Option Handle) _ s => s.regs.rax.toBitVec.toNat = o.getD 0 ∧ o.getD 0 < 2 ^ 32, need := ng } (fun _ _ _ _ => True)
    (fun _ σ x φ _ σ' x' φ' => σ' = σ ∧ x' = x ∧ φ' = φ) (fun h fe e => wantGetH e fe h) ConLecheX86.Prove.F7.fuelTop

/-- **A form kept at an application is a lambda without open variables.** -/
def HeadLamOK (W : KView) [XHost] : Prop :=
  ∀ {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {p q f a : Handle}, KRep (KView.withEnv W) fe x σ → σ.store.viewE? p = some (.app f a) →
    σ.getW p = some q → (∃ ty b, σ.store.viewE? q = some (.lam ty b)) ∧ σ.store.lbr q = 0

/-- **What the hit and the chain ask of `kr_x_get`.** -/
structure ChainGet (W : KView) [XHost] : Prop where
  get : (wantQC (KView.withEnv W) 72).Meets 0 (Kraken.Labels.label! "kr_x_get")
  lam : HeadLamOK W

end ConLecheX86.F2.Prove.Head
