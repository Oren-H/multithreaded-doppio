import ConLecheX86.F2.Prove.F11.G4.P0bAssembly
import ConLecheX86.F2.Prove.F11.G4.P0bREcc
import ConLecheX86.F2.Prove.F11.G4.P0bRPv
import ConLecheX86.F2.Prove.F11.G4.P0bRHit
import ConLecheX86.F2.Prove.F11.G4.P0bRCallsMain
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.F2.Prove.F11.G4.P0b
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code code_eq_text)

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

/-- **`ib_class_gen_rule` meets `genRuleC T nd`, given its regions `rof` and `cp2`**. -/
theorem gr_meets_of {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hRrof : ∀ (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) (r : Nat),
      (gcuts T nd a R ra t).Region ((ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Outcome 0 a R ra t) (.rof g r))
    (hRcp2 : ∀ (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T),
      (gcuts T nd a R ra t).Region ((ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Outcome 0 a R ra t) (.cp2 g)) :
    (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (gcuts T nd x R ra t).runs_label
    (fun | .entry => ConLecheX86.F2.Prove.F11.G4.P0bREcc.gr_entry T hk nd x R ra t
         | .hit j lw => ConLecheX86.F2.Prove.F11.G4.P0bRHit.gr_hit T hk nd hal hop hpd x R ra t j lw
         | .pv g => ConLecheX86.F2.Prove.F11.G4.P0bRPv.gr_pv T hk nd hal hsv x R ra t g
         | .calls g => ConLecheX86.F2.Prove.F11.G4.P0bRCalls.gr_calls T hk nd hal hsv hih han x R ra t g
         | .rof g r => hRrof x R ra t g r
         | .cp1 g => ConLecheX86.F2.Prove.F11.G4.P0bREcc.gr_cp1 T hk nd x R ra t g
         | .cp2 g => hRcp2 x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.P0bCuts
