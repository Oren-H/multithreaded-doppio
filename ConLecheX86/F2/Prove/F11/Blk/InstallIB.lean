import ConLecheX86.F2.Prove.F11.Blk.InstallIBComp
import ConLecheX86.F2.Prove.F11.Blk.InstallIBEntry
import ConLecheX86.F2.Prove.F11.Blk.InstallIBMem
import ConLecheX86.F2.Prove.F11.Blk.InstallIBCtorB
import ConLecheX86.F2.Prove.F11.Blk.InstallIBRecW
import ConLecheX86.F2.Prove.F11.Blk.InstallIBIndAsm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Blk.InstallIBCuts
import AsmRead
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F11.Blk.InstallIBEntry
import ConLecheX86.Prove.F11.Blk.InstallIBMem
import ConLecheX86.Prove.F11.Blk.InstallIBCtorB
import ConLecheX86.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.Prove.F11.Blk.InstallIBModel
import ConLecheX86.Prove.F11.Blk.InstallIBBumpRecs
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.Prove.F11.Blk.RecFireLv
import ConLecheX86.Prove.F11.Blk.RecFireWords
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.Prove.F11.Blk.RecFireLvD
import ConLecheX86.Prove.F11.Blk.LevelsLive
import ConLecheX86.Prove.F11.Blk.InstallIBIndAsm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

/-- **`ib_install` meets `installIC`** on every host that holds this file's code, at every placement `k`. -/
theorem ib_install_meets_code {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 160 + nc ≤ nd)
    (hA : (allocIC (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hIR : (isRecC (envTier W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hCA : (capsC (envTier W K I hI hN) FA nc).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hRF : (ConLecheX86.F2.Prove.F11.Tbl.recFireC (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_rec_fire"))
    (hCM : (crecMakeGIC W K I hI hN nc).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hOP : (ovlPushICN (envTier W K I hI hN) CR0 nc).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (installIC (envTier W K I hI hN) CR0 FA nd).Meets 0 (Kraken.Labels.label! "ib_install") :=
  ib_install_meets_code_of hk FA nd
    (fun a F ra t => r_entry hk FA nd nc (by omega) hA hIR a F ra t)
    (fun a F ra t dl isRec i m => r_ind_asm hk FA nd nc (by omega) hCA hCM hOP a F ra t dl isRec i m)
    (fun a F ra t dl isRec mi m => r_mem hk FA nd nc (by omega) a F ra t dl isRec mi m)
    (fun a F ra t dl isRec mi ciF2 m => r_ctorB hk FA nd nc (by omega) hCM hOP a F ra t dl isRec mi ciF2 m)
    (fun a F ra t dl isRec r m => r_recW hk FA nd nc (by omega) hRF hCM hOP a F ra t dl isRec r m)

theorem code_eq_text_f2 : code = ConLecheX86.Text.F2.fn.ib_install := by rfl

theorem ib_install_meets_text {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 160 + nc ≤ nd)
    (hA : (allocIC (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hIR : (isRecC (envTier W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hCA : (capsC (envTier W K I hI hN) FA nc).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hRF : (ConLecheX86.F2.Prove.F11.Tbl.recFireC (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_rec_fire"))
    (hCM : (crecMakeGIC W K I hI hN nc).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hOP : (ovlPushICN (envTier W K I hI hN) CR0 nc).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (installIC (envTier W K I hI hN) CR0 FA nd).Meets 0 (Kraken.Labels.label! "ib_install") := by
  refine ib_install_meets_code (k := k) ?_ FA nd nc hnc hA hIR hCA hRF hCM hOP
  rw [code_eq_text_f2]; exact hk

end ConLecheX86.F2.Prove.F11.Blk.IIns
