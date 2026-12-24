import ConLecheX86.Prove.F9.PinsC.ReducePin

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt)

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## The ghost values and the cuts -/

variable [XHost] (A : ArmsI)

abbrev nameW (x : AArgs A RecK) : BitVec 32 := (x.d.dw.getD (4 * x.a.k + 1) 0#64).extractLsb' 0 32

/-! ## The hypotheses of every region (the theorem's, `reduce_pin_meets`) -/

structure RPH (T : Tables) : Prop where
  hT : TablesKeep T
  hP : PinsCI A T
  hfv : AtDecl A
  hK : ∀ wk V ci v, A.K.reducePinH wk V ci v = NatPins.checkReducePinH A.C V ci ci.cv.name v
  hL : CoreLaws A.C
  hQM : MkQ T
  hR : RecFacts A
  hPM : pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches")
  hEF : envFindC.Meets 0 (Kraken.Labels.label! "env_find")
  hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard")
  hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq")
  hM : MkApp.mkAppC.Meets 0 (Kraken.Labels.label! "st_mk_app")

theorem RPH.hTop {A : ArmsI} {T : Tables} (_H : RPH A T) :
    ∀ x : AArgs A RecK, RecOK A x.d x.σ x.a → x.d.top ≤ x.d.bw.length := by
  intro x h
  obtain ⟨-, hshape, -, -⟩ := h
  obtain ⟨-, -, -, -, htop, -, -⟩ := hshape
  exact htop

section Regions

variable {A} {k : Nat} (hk : XInfixAt code k) {T : Tables} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

/-- The post of every region: the contract's outcome at the call. -/
abbrev KPost : MachineState → Prop := (reducePinC A).Outcome 0 x R ra t

end Regions

end ConLecheX86.Prove.F9.PinsC.ReducePin
