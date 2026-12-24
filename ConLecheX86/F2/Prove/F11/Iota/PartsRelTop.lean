import ConLecheX86.F2.Prove.F11.Iota.PartsRel
import ConLecheX86.F2.Tie
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.PartsRelCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsRelForms
import ConLecheX86.F2.Prove.F11.Iota.PartsRelModel
import ConLecheX86.F2.Prove.F11.Iota.PartsRelRec
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot
import ConLecheX86.F2.Prove.F11.Iota.PartsRelYes243
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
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
import ConLecheX86.Prove.F11.Iota.ListLvlEqText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota.PartsRel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

/-- The code of `ib_iota_parts_rel` meets `iotaPartsRelCA T L (80 + nd)`, from the one region, relative to its
five callees (`lps_eq`, `ib_list_lvl_eq`, `ib_strip_pis`, and `ib_list_ann_eq` in its two forms). -/
theorem pr_meets_code {k : Nat} (hk : XInfixAt IotaPartsRel.code k) (L : EnvLink T.V) (nd : Nat)
    (hlps : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hll : (listLvlEqCA T 0).Meets 0 (Kraken.Labels.label! "ib_list_lvl_eq"))
    (hsps : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hlaR : (listAnnEqCR T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (hla : (listAnnEqCA T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq")) :
    (iotaPartsRelCA T L (80 + nd)).Meets 0 (Kraken.Labels.label! "ib_iota_parts_rel") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts T L (80 + nd) x R ra t).runs_label
    (fun | .entry => r_entry T hk L nd hlps hll hsps hlaR hla x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
  simp only [cuts]
  simp only [iotaPartsRelCA, ibKW, ibWC, ibC, sigPRA, memRegion_zero, emp_sepConj] at hmem
  xsep hmem

theorem ib_iota_parts_rel_meetsA {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_rel k) (L : EnvLink T.V) (nd : Nat)
    (hlps : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hll : (listLvlEqCA T 0).Meets 0 (Kraken.Labels.label! "ib_list_lvl_eq"))
    (hsps : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hlaR : (listAnnEqCR T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (hla : (listAnnEqCA T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq")) :
    (iotaPartsRelCA T L (80 + nd)).Meets 0 (Kraken.Labels.label! "ib_iota_parts_rel") := by
  have hk1 : XInfixAt ConLecheX86.Text.F11IotaRead1.fn.ib_iota_parts_rel k :=
    (ConLecheX86.F2.Tie.Checker5_ib_iota_parts_rel_f2.trans
      ConLecheX86.Compose.CutTieC3.F11IotaRead1_ib_iota_parts_rel_c3) ▸ hk
  exact pr_meets_code T (XInfixAt.append_left (XInfixAt.append_left (ListLvlEq.code_eq_text ▸ hk1))) L nd hlps
    hll hsps hlaR hla

end ConLecheX86.F2.Prove.F11.Iota.PartsRel
