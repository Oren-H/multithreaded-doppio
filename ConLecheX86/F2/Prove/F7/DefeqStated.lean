import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqEntry
import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86.Hand.Prove.F7.DefeqPair
import ConLecheX86.Hand.Prove.F7.DefeqPairPut
import ConLecheX86.F2.Prove.F7.V13.Body
import ConLecheX86.F2.Prove.F7.V13.CtorTarget
import ConLecheX86.F2.Prove.F7.V13.DefeqLazy
import ConLecheX86.F2.Prove.F7.V13.QuickDefeqNe
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.DefeqCtorT
import ConLecheX86.F2.Prove.F7.DefeqCtor
import ConLecheX86.F2.Prove.F7.DefeqLazy
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqStated

/-- `defeq_lazy`'s model over the unfolding `UW`: the loop that unfolds one side several times and the projection loop's step, both over `UW`. -/
noncomputable abbrev lazyU (UW : Loop.UnfoldM) : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe => M3c.defeqLazyLHF2 e k fe (M3c.propIrrelSHF2 k fe) (M3c.lazyDeltaStepUHF2 e k fe (UW e k fe))
    (fun d a b => M3c.lazyLoopHF2 e k fe (UW e k fe) (M3c.codedH fe) d defeqLoopFuel a b)

/-- **The comparison's body over the unfolding `UW`.** -/
noncomputable abbrev bodyU (UW : Loop.UnfoldM) : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe => M3c.defeqBodyLH e k fe (lazyU UW e k fe)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : Loop.UnfoldM)

/-- `lazy_delta`'s contract in the form that `defeq_lazy` calls: the rank's bound says that `S_FUEL` is below the loops' rounds. -/
theorem lazyDelta2_of_lazyLC {n : Nat} (hld : (Loop.lazyLC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta")) :
    (V13.DefeqLazy.lazyDelta2C V K (fun e k fe d a b => M3c.lazyLoopHF2 e k fe (UW e k fe) (M3c.codedH fe) d defeqLoopFuel a b) n).Meets 0
      (Kraken.Labels.label! "lazy_delta") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, hregs, hrep, hn, htop, hrest⟩ := hargs
  have hpos : 1 ≤ fuelTop := by delta fuelTop; omega
  exact hld x R ra t hcall ⟨⟨h14, h15, hregs, hrep, Nat.le_trans hn (Nat.min_le_left _ _), htop, hrest⟩, by omega⟩ hacc hstk

end ConLecheX86.F2.Prove.F7.DefeqStated
