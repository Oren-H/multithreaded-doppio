import ConLecheX86.F2.Prove.F11.G4.P6PB
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Read
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4.P6SpecText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.Close
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.P6.PB
open ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders (code code_eq_text)

variable [XHost] (T : TierI)

theorem pb_meets_of_regions {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hloop : ∀ (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T),
      (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.loop g))
    (hfind : ∀ (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (f : GF T),
      (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.find f))
    (hty : ∀ (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (y : GT T),
      (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.ty y)) :
    (pbC T nd).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun
      | .entry => r_entry T hk nd hal0 x R ra t
      | .par j => r_par T hk nd x R ra t j
      | .loop g => hloop x R ra t g
      | .find f => hfind x R ra t f
      | .ty y => hty x R ra t y
      | .none g => r_none T hk nd x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_class_prefix_binders_meets_of_regions {k : Nat} (nd : Nat)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_prefix_binders k)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hloop : ∀ (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T),
      (cuts T (nd + 208) a R ra t).Region ((pbC T (nd + 208)).Outcome 0 a R ra t) (.loop g))
    (hfind : ∀ (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (f : GF T),
      (cuts T (nd + 208) a R ra t).Region ((pbC T (nd + 208)).Outcome 0 a R ra t) (.find f))
    (hty : ∀ (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (y : GT T),
      (cuts T (nd + 208) a R ra t).Region ((pbC T (nd + 208)).Outcome 0 a R ra t) (.ty y)) :
    (pbC T (nd + 208)).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders") :=
  pb_meets_of_regions T (code_eq_text ▸ hk) (nd + 208) hal0 hloop hfind hty

end ConLecheX86.F2.Prove.F11.G4.P6.Close
