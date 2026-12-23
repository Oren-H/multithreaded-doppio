import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsEntry
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCtor
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsFilt
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCls
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinBProof
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinCProof
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoin
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinB
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinC
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinLend
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinLib
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsEntry
import ConLecheX86.Prove.F11.G4T.ClassesCtorsCtor
import ConLecheX86.Prove.F11.G4T.ClassesCtorsFilt
import ConLecheX86.Prove.F11.G4T.ClassesCtorsCls
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinBProof
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinCProof
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoin
import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4T.ASpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code code_eq_text)

variable (T : TierI) [XHost]

/-- **The fixpoint of the cut table**: the six regions give the contract, at every placement `k` of the code. -/
theorem cc_meets_regions {k : Nat} (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (hE : EntryRegion T L nd) (hC : ClsRegion T L nd) (hCt : CtorRegion T L nd) (hF : FiltRegion T L nd)
    (hFd : FiltdRegion T L k nd) (hJ : JoinRegion T L k nd) :
    (classesCtorsC T L nd).Meets 0 (Kraken.Labels.label! "ib_classes_ctors") := by
  intro a R ra t hcall hargs hacc _hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T L nd a R ra t).runs_label
    (fun
      | .entry => hE a R ra t
      | .cls G => hC a R ra t G
      | .ctor G J => hCt a R ra t G J
      | .filt G J Fl => hF a R ra t G J Fl
      | .filtd G J Fl => hFd a R ra t G J Fl (fun g O s hp hm => hJ a R ra t G g J Fl O s hp hm))
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem classes_ctors_meets_of_regions {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_classes_ctors k)
    (nd nO nF nA nI nP : Nat)
    (hnd : 160 + max nO (max nF (max nA (max (16 + nI) (nP + 48)))) ≤ nd)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (_hms : MinorSlot.minorSlotC.Meets 0 (Kraken.Labels.label! "ib_class_minor_slot"))
    (_hop : (openPisEC T nO).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfo : (ConLecheX86.F2.Prove.F11.G4T.FieldsOf.fieldsOfEC T nF).Meets 0 (Kraken.Labels.label! "ib_class_fields_of"))
    (hfa : (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC T nA).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree"))
    (L : F2.Prove.F11.Leaf.EnvLink T.V)
    (hct : (ConLecheX86.F2.Prove.F11.G4T.FSpec.ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hFd : FiltdRegion T L k nd) :
    (classesCtorsC T L nd).Meets 0 (Kraken.Labels.label! "ib_classes_ctors") := by
  have hk' : XInfixAt code k := code_eq_text ▸ hk
  have h160 : 160 ≤ nd := by omega
  have h176 : 176 + nI ≤ nd := by omega
  have h208 : 208 + nP ≤ nd := by omega
  have hnF : 160 + nF ≤ nd := by omega
  have hnA : 160 + nA ≤ nd := by omega
  exact cc_meets_regions T L nd (entry_region T hk' L nd h160 halloc) (cls_region T hk' L nd h160 halloc)
    (ctor_region T hk' L nd h160 halloc) (filt_region T hk' L nd) hFd
    (join_region T L hk' hnF hnA hfo halloc hfa
      (joinB_region T hk' L nd nI h176 hct (joinC_region T L hk' nd nP h208 hip)))

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
