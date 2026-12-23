import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.Prove.F11.Tbl.RecFireLev
import ConLecheX86.Prove.F11.Tbl.CheckTables151
import ConLecheX86.Prove.F11.Tbl.SpbLemmas
import ConLecheX86.Prove.Lvl.EquivModel
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.View.Laws.KeptStep
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F5.Spine
import AsmRead
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Compose.Bridge.LeafAbsA
import ConLecheX86.Compose.Bridge.AbsKnot
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Walk.AbsGoMeets
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.MkProjHdr
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F5c.LPLend
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeStated
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed.CD

variable [XHost]

section Install

open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.F2.Prove.F11.Blk

theorem ib_install_prefix_closed_of
    (ib_install_prefix_meets : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_install_prefix k →
      ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)),
      ConLecheX86.F2.Prove.F11.Blk.InstBridge W → ∀ (nd nc : Nat), 64 + nc ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) nc).Meets 0
        (Kraken.Labels.label! "ovl_pop_to") →
      crecMakeEnvC.Meets 0 (Kraken.Labels.label! "ib_crec_make") →
      ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block") →
      (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC W K I hI hN nd).Meets 0
        (Kraken.Labels.label! "ib_install_prefix"))
    (f_env_install_block : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.env_install_block k →
      ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16
        (Kraken.Labels.label! "env_install_block"))
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (Bg : ConLecheX86.F2.Prove.F11.Blk.InstBridge W) (nd nc : Nat) (hnc : 64 + nc ≤ nd)
    {k k_cm k_eb : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install_prefix k)
    (p_ib_crec_make : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k_cm)
    (p_env_install_block : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k_eb)
    (hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN
        (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) nc).Meets 0
      (Kraken.Labels.label! "ovl_pop_to")) :
    (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC W K I hI hN nd).Meets 0
      (Kraken.Labels.label! "ib_install_prefix") :=
  ib_install_prefix_meets hk W K I hI hN Bg nd nc hnc hPT
    (ConLecheX86.F2.Prove.F11.Blk.Stated.ib_crec_make_meets1 p_ib_crec_make)
    (f_env_install_block p_env_install_block)

end Install

/-! ## The nest value's type instantiation, and `ib_gen_major` -/

end ConLecheX86.F2.Compose.Closed.CD
