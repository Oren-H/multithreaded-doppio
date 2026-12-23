import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestCycleN

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

variable (T : TierI)

/-- **The seven at fuel at most `f`**, each at its own need (ctors inside a frame). -/
def CycleN (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (N : ConLecheX86.Prove.F11.Nest.CycleNd) (L : CycleAt) (f : Nat) : Prop :=
  (npCf T N.nP f).Meets L.dP L.eP ∧ (nfdCf T N.nD f).Meets L.dD L.eD ∧ (ncsCf T EL N.nS f).Meets L.dS L.eS ∧
    (nfCf T N.nF f).Meets L.dF L.eF ∧ (ncnCf T N.nN f).Meets L.dN L.eN ∧ (nckCf T N.nK f).Meets L.dK L.eK ∧
    (ncCf T N.nC f).Meets L.dC L.eC

/-- **The cycle closes, a need per function** (strong induction on the fuel bound; inside one bound, the stages in
the model's order): each function at `f` from everything at every `g < f` and every lower stage at `f`. -/
theorem cycleN_induct {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {N : ConLecheX86.Prove.F11.Nest.CycleNd} {L : CycleAt}
    (hP : ∀ f, (∀ g < f, CycleN T EL N L g) → (npCf T N.nP f).Meets L.dP L.eP)
    (hD : ∀ f, (∀ g < f, CycleN T EL N L g) → (npCf T N.nP f).Meets L.dP L.eP →
      (nfdCf T N.nD f).Meets L.dD L.eD)
    (hS : ∀ f, (∀ g < f, CycleN T EL N L g) → (npCf T N.nP f).Meets L.dP L.eP →
      (nfdCf T N.nD f).Meets L.dD L.eD → (ncsCf T EL N.nS f).Meets L.dS L.eS)
    (hF : ∀ f, (∀ g < f, CycleN T EL N L g) → (npCf T N.nP f).Meets L.dP L.eP →
      (nfdCf T N.nD f).Meets L.dD L.eD → (ncsCf T EL N.nS f).Meets L.dS L.eS →
      (nfCf T N.nF f).Meets L.dF L.eF)
    (hN : ∀ f, (∀ g < f, CycleN T EL N L g) → (npCf T N.nP f).Meets L.dP L.eP →
      (nfdCf T N.nD f).Meets L.dD L.eD → (ncsCf T EL N.nS f).Meets L.dS L.eS →
      (nfCf T N.nF f).Meets L.dF L.eF → (ncnCf T N.nN f).Meets L.dN L.eN)
    (hK : ∀ f, (∀ g < f, CycleN T EL N L g) → (npCf T N.nP f).Meets L.dP L.eP →
      (nfdCf T N.nD f).Meets L.dD L.eD → (ncsCf T EL N.nS f).Meets L.dS L.eS →
      (nfCf T N.nF f).Meets L.dF L.eF → (ncnCf T N.nN f).Meets L.dN L.eN → (nckCf T N.nK f).Meets L.dK L.eK)
    (hC : ∀ f, (∀ g < f, CycleN T EL N L g) → (npCf T N.nP f).Meets L.dP L.eP →
      (nfdCf T N.nD f).Meets L.dD L.eD → (ncsCf T EL N.nS f).Meets L.dS L.eS →
      (nfCf T N.nF f).Meets L.dF L.eF → (ncnCf T N.nN f).Meets L.dN L.eN → (nckCf T N.nK f).Meets L.dK L.eK →
      (ncCf T N.nC f).Meets L.dC L.eC) :
    ∀ f, CycleN T EL N L f := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    have p := hP f ih
    have d := hD f ih p
    have s := hS f ih p d
    have fr := hF f ih p d s
    have n := hN f ih p d s fr
    have k := hK f ih p d s fr n
    exact ⟨p, d, s, fr, n, k, hC f ih p d s fr n k⟩

/-- **The seven unindexed contracts, a need per function**, from the cycle at every fuel and the root ctors from
fields at every fuel. -/
theorem cycleN_meets {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {N : ConLecheX86.Prove.F11.Nest.CycleNd} {L : CycleAt} (hcyc : ∀ f, CycleN T EL N L f)
    (hR : (∀ f, (nfdCf T N.nD f).Meets L.dD L.eD) → (ncsCroot T EL N.nS).Meets L.dS L.eS) :
    (npC T N.nP).Meets L.dP L.eP ∧ (nfdC T N.nD).Meets L.dD L.eD ∧ (ncsC T EL N.nS).Meets L.dS L.eS ∧
      (nfC T N.nF).Meets L.dF L.eF ∧ (ncnC T N.nN).Meets L.dN L.eN ∧ (nckC T N.nK).Meets L.dK L.eK ∧
      (ncC T N.nC).Meets L.dC L.eC :=
  ⟨npC_of_fuel T (fun f => (hcyc f).1), nfdC_of_fuel T (fun f => (hcyc f).2.1),
    ncsC_of_fuel T (hR (fun f => (hcyc f).2.1)) (fun f => (hcyc f).2.2.1),
    nfC_of_fuel T (fun f => (hcyc f).2.2.2.1), ncnC_of_fuel T (fun f => (hcyc f).2.2.2.2.1),
    nckC_of_fuel T (fun f => (hcyc f).2.2.2.2.2.1), ncC_of_fuel T (fun f => (hcyc f).2.2.2.2.2.2)⟩

end ConLecheX86.F2.Prove.F11.Nest
