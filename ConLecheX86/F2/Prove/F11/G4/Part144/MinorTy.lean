import ConLecheX86.F2.Prove.F11.G4.Part144.MtREntry
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRLoop238
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRConcl
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRCp1
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRCp2
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRRet
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.ReplacePure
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
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtREntry
import ConLecheX86.Prove.F11.G4.Part144.MtRLoop
import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.G4.Part144.MtRO
import ConLecheX86.Prove.F11.G4.Part144.MtModel
import ConLecheX86.Prove.F11.G4.Part144.MtGiveBack238
import ConLecheX86.Prove.F11.G4.Part144.MtRConclB
import ConLecheX86.Prove.F11.G4.Part144.MtRLoopB
import ConLecheX86.Prove.F11.G4.Part144.MtIhsStep153
import ConLecheX86.Prove.F11.G4.Part144.MtRConcl
import ConLecheX86.Prove.F11.G4.Part144.MtRCp1
import ConLecheX86.Prove.F11.G4.Part144.MtRCp2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6 hiding mtC pbC
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-- **`ib_class_minor_ty` meets its contract**, at every placement of the code the tree reads from the pinned
text, whenever its thirteen callees meet theirs: the regions of the six cuts, run from the entry. -/
theorem ib_class_minor_ty_meets_code {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const")) :
    (mtC T (nd + 64)).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts2 T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd hal htm hop hpd hih han hmv hap hbd hct hsl hsf hmc x R ra t
         | .loop g => r_loop_w238 T hk nd hal htm hop hpd hih han hmv hap hbd hct hsl hsf hmc x R ra t g
         | .concl g => r_concl T hk nd hal htm hop hpd hih han hmv hap hbd hct hsl hsf hmc x R ra t g
         | .cp1 g j => r_cp1 T hk nd hal htm hop hpd hih han hmv hap hbd hct hsl hsf hmc x R ra t g j
         | .cp2 g j => r_cp2 T hk nd hal htm hop hpd hih han hmv hap hbd hct hsl hsf hmc x R ra t g j
         | .ret g v => r_ret T hk nd hal htm hop hpd hih han hmv hap hbd hct hsl hsf hmc x R ra t g v)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

/-- **`ib_class_minor_ty` meets its contract (THE RESULT)**: the same, at the pinned text itself
(`P6Stated.ib_class_minor_ty_meets`). -/
theorem ib_class_minor_ty_meets (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_minor_ty k)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const")) :
    (mtC T (nd + 64)).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty") :=
  ib_class_minor_ty_meets_code T (code_eq_text ▸ hk) nd hal htm hop hpd hih han hmv hap hbd hct hsl hsf hmc

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
