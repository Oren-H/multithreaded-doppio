import ConLecheX86.F2.Prove.F11.G4T.K53EEntry
import ConLecheX86.F2.Prove.F11.G4T.K53EApp
import ConLecheX86.F2.Prove.F11.G4T.K53ENames
import ConLecheX86.F2.Prove.F11.G4T.K53ED
import ConLecheX86.F2.Prove.F11.G4T.K53EErase
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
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
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

variable (T : TierI) [XHost]

/-- **`ib_target_k53` meets `k53EC T nd`**, relative to its callees' contracts,
`ib_target_k53_erase` at `eraseEC` and `ib_target_class_match` at `tcmEC`. -/
theorem ib_target_k53_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    {nd nde ndc ndp ndn ndt : Nat}
    (hnd : 160 + nde ≤ nd ∧ 160 + ndc ≤ nd ∧ 160 + ndp ≤ nd ∧ 160 + ndn ≤ nd ∧ 160 + ndt ≤ nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (her : (ConLecheX86.F2.Prove.F11.G4T.K53Erase.eraseEC T nde).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase"))
    (hle : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmc : (mkConstK T ndc).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hma : (mkAppK T.V ndp).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hno : (nestOccRK T ndn).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (htc : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcmEC T ndt).Meets 0 (Kraken.Labels.label! "ib_target_class_match")) :
    (k53EC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53") := by
  have h := ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.code_eq_text ▸ hk
  rw [ConLecheX86.F2.Prove.F11.G4T.K53Erase.code_split] at h
  have h' := h.append_left
  obtain ⟨h1, h2, h3, h4, h5⟩ := hnd
  exact k53_of_regionsE T h' (by omega) (reg_entryE T h' h1 hsp her hle hsl hsf hal)
    (reg_dE T h' h1 h2 her hle hmc) (regApp_ofE T h' h3 hma hal) (regNames_ofE T h' h4 h5 hno htc)

end ConLecheX86.F2.Prove.F11.G4T.K53
