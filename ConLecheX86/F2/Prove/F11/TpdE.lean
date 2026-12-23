import ConLecheX86.F2.Prove.F11.TpdEEntry
import ConLecheX86.F2.Prove.F11.TpdELoop
import ConLecheX86.F2.Prove.F11.TpdEExit
import ConLecheX86.F2.Prove.F11.TpdER2
import ConLecheX86.F2.Prove.F11.TpdER3
import ConLecheX86.F2.Prove.F11.PartTpd
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.PartKLend
import ConLecheX86.F2.Prove.F11.TpdExit
import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.TpdLoop
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F11.TpdOwe
import ConLecheX86.F2.Prove.F11.TpdR2
import ConLecheX86.F2.Prove.F11.TpdR3
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)
open ConLecheX86.F2.Prove.F11.Dmatch.TcmEC (tpdEC)

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
/-- **`ib_target_params_defeq`'s code meets `tpdEC T nd`**, at every placement, relative to its six callees. -/
theorem tpd_meets_codeE {k : Nat} (hk : XInfixAt code k) (nd nh nr nc : Nat) (hnd : 120 ≤ nd)
    (hnh : 128 + nh ≤ nd) (hnr : 128 + nr ≤ nd) (hnc : 128 + nc ≤ nd)
    (hna : 128 + TargetAbs.taNeed ≤ nd)
    (hhlb : (hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T nr).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (replaceCanonK T nc).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs"))
    (hinf : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (hbv : ConLecheX86.F2.Prove.F11.Tpd3.BvarBound65536 T.V) (hbw : ConLecheX86.F2.Prove.F11.Tpd3.SatWalkOK T) :
    (tpdEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cutsE T nd x R ra t).runs_label ?_ .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem
  rintro (_ | g | ⟨g, j, κ⟩ | g | ⟨g, aH, bH⟩ | g | g | g | ⟨g, v⟩)
  · exact r_entryE T hk nd hnd x R ra t
  · exact r_loopE T hk nd nh nr nc hnh hnr hnc hna hhlb hfr hrc habs hinf hdq hbv hbw x R ra t g
  ·
    match j with
    | 0 =>
      intro s hpre m hm; obtain ⟨⟨hp, rfl⟩, he⟩ := hpre
      exact r_c1_viewE T hk nd nh hnd hnh hhlb hbv hbw x R ra t g s ⟨⟨hp, rfl⟩, he⟩ m hm
    | 1 =>
      intro s hpre m hm; obtain ⟨⟨hp, rfl⟩, he⟩ := hpre
      exact r_c2E T hk nd nr hnd hnr hfr x R ra t g s ⟨⟨hp, rfl⟩, he⟩ m hm
    | 2 =>
      intro s hpre m hm; obtain ⟨⟨hp, rfl⟩, he⟩ := hpre
      exact r_c3E T hk nd nr hnd hnr hfr x R ra t g s ⟨⟨hp, rfl⟩, he⟩ m hm
  · exact r_c4E T hk nd nh nr nc hnh hnr hnc hna hnd hhlb hfr hrc habs hinf hdq x R ra t g
  · exact r_c6E T hk nd nh nr nc hnh hnr hnc hna hnd hhlb hfr hrc habs hinf hdq x R ra t g aH bH
  · exact r_nextE T hk nd x R ra t g
  · exact r_exitEE T hk nd x R ra t g hnd
  · exact r_exitFE T hk nd x R ra t g
  · exact r_retE T hk nd x R ra t g v hnd

theorem ib_target_params_defeq_meets_env
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_params_defeq k) (nd nh nr nc : Nat)
    (hnh : 128 + nh ≤ nd) (hnr : 128 + nr ≤ nd) (hnc : 128 + nc ≤ nd)
    (hna : 128 + TargetAbs.taNeed ≤ nd)
    (hhlb : (hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T nr).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (replaceCanonK T nc).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs"))
    (hinf : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (hbv : ConLecheX86.F2.Prove.F11.Tpd3.BvarBound65536 T.V) (hbw : ConLecheX86.F2.Prove.F11.Tpd3.SatWalkOK T) :
    (tpdEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq") :=
  tpd_meets_codeE T (code_f2 ▸ hk) nd nh nr nc (by omega) hnh hnr hnc hna hhlb hfr hrc habs hinf hdq hbv hbw

end
end ConLecheX86.F2.Prove.F11.PartTpd
