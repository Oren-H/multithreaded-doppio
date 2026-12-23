import ConLecheX86.F2.Prove.F11.Iota.PartsOfTop
import ConLecheX86.F2.Prove.F11.Iota.PartsOfFdOut
import ConLecheX86.F2.Prove.F11.Iota.PartsOfIdx
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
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
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfEntry
import ConLecheX86.Prove.F11.Iota.PartsOfNone
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.PartsOfForms
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86Text.F11IotaRead1
import ConLecheX86.Prove.F11.Iota.PartsOfFdOut
import ConLecheX86.Prove.F11.Iota.PartsOfIdx

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

/-- **`ib_iota_parts_of`** meets `iotaPartsOfC`. -/
theorem ib_iota_parts_of_meets_r {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_of k)
    (nd : Nat) (hnd : nd + 64 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hll : (liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hdv : (dropVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars")) :
    (iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of") :=
  ib_iota_parts_of_meets_of_loops T hk nd hnd hal hsp hll hpt hsl hsf hdv
    (fun a R ra t tys inner j out σj xj φj =>
      r_fd2 T (code_eq_textF2 ▸ hk) nd hnd hal hll hpt hsl hsf a R ra t tys inner j out σj xj φj)
    (fun a R ra t tys inner fds tt args kk outI σk xk φk =>
      r_idx T (code_eq_textF2 ▸ hk) nd hdv hll a R ra t tys inner fds tt args kk outI σk xk φk)

/-- **`ib_iota_parts_of`** meets `iotaPartsOfC`. -/
theorem ib_iota_parts_of_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_of k)
    (nd : Nat) (hnd : nd + 64 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hll : (liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hdv : (dropVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars")) :
    (iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of") :=
  ib_iota_parts_of_meets_r T hk nd hnd hal hsp hll hpt hsl hsf hdv

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
