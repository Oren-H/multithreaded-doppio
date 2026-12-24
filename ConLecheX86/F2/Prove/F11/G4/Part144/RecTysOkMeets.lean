import ConLecheX86.F2.Prove.F11.G4.Part144.RecTysOkFv
import ConLecheX86.F2.Prove.F11.G4.Part144.RecTysOkLoop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOk
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P5Bridge
import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5GrtEntry
import ConLecheX86.F2.Prove.F11.G4.P5GrtMeets
import ConLecheX86.F2.Prove.F11.G4.P5GrtModel
import ConLecheX86.F2.Prove.F11.G4.P5GrtRuns
import ConLecheX86.F2.Prove.F11.G4.P5GrtTailWIP
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.Wscoped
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
import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOkText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Meets
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.F2.Prove.F11.G4.P5
open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

/-- **`ib_class_rec_tys_ok` meets `rtoC T mode nd`**: the statement of `P5.Stated.ib_class_rec_tys_ok_meets`. -/
theorem ib_class_rec_tys_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok k)
    (mode : ConLeche.CheckMode) (nd nc : Nat) (hnc : nc + 80 ≤ nd)
    (hgrt : (grtC T nc).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty"))
    (hef : (envFindK T nc).Meets 0 (Kraken.Labels.label! "env_find"))
    (hls : (litShapeK T nc).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hnn : (nameNodupIC T nc).Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hlb : (hasLooseBVarInK T nc).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlp : (allLPK T nc).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (constsResolveK T nc).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hMH : (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nc).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hin : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T nc).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (rtoC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok") := by
  have hk' : XInfixAt ConLecheX86.F2.Prove.F11.G4.P5.CodeRto.code k := ConLecheX86.F2.Prove.F11.G4.P5.CodeRto.code_eq_text ▸ hk
  exact Rto.rto_meets_code T hk' mode nd
    (fun a R ra t g => Loop.r_loop_of T hk' mode nd nc hnc hgrt hef hls hnn hlb a R ra t g)
    (fun a R ra t g => Fv.r_fv T hk' mode nd nc hnc hlp hcr hMH hin hes hdq a R ra t g) hal

end ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Meets
