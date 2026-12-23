import ConLecheX86.F2.Prove.F11.G4.P3SeedsMajor
import ConLecheX86.F2.Prove.F11.G4.P3SeedsDs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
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
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P3SeedsMajor
import ConLecheX86.Prove.F11.G4.P3SeedsDs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds (NctxRO Args TmajSeedRO msSeedRO cells regs KeyMade SeedsMade seedsEnd SeedsGaps out sig)

variable [XHost] (T : TierI)

/-- **`ib_class_seeds` meets its strong contract** on every host that holds the file's code, at every placement
`k`. -/
theorem seeds_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.code k) (nd : Nat)
    (hno : ∀ S B x, SepProp.NoRO (KCells T.V S B x))
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hra : (replaceAppsEC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_apps"))
    (hrf : (replaceFVarsEC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) :
    (seedsEqC T nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd halloc x R ra t
      | .major g => r_major T hk nd halloc x R ra t g
      | .ds h => r_ds T hk nd hno hra hrf x R ra t h)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_class_seeds_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_seeds k) (nd : Nat)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hno : ∀ S B x, SepProp.NoRO (KCells T.V S B x))
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hra : (replaceAppsEC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_apps"))
    (hrf : (replaceFVarsEC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) :
    (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds") :=
  seedsC_of_eq T L nd (seeds_meets_code T (code_eq_text2 ▸ hk) nd hno halloc hra hrf)

end ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
