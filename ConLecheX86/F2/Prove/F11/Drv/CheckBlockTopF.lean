import ConLecheX86.F2.Prove.F11.Drv.CheckBlockDoneF
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockAtPassRecG
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlock
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLoops
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.TierXW
import ConLecheX86.F2.Prove.F11.View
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

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11.Drv.CheckBlockCode (code code_eq_text)
open ConLecheX86.Prove.F11.G0 (nameNodupC)
open ConLecheX86.F2.Prove.F11.Drv.ReduceMembers (rmIC)

section TopF

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

/-- `r_doneF` supplies the composition's `DoneRegion`. -/
theorem doneRegion_ofF (nr np nt nl no : Nat)
    (hle : 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd)
    (PRf : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive)
    (hPL : ∀ st st' q, Store.Ext st st' → PL st q → PL st' q)
    (hPRreg : ∀ (Ex : ConLecheX86.Prove.Env.EnvImg) (st : Store) (R : RO) (b : Blk) (blk : List CInfoH)
      (pp : BitVec 64) (q : BlockPass) (r1 r2 : BitVec 64), PRf Ex st R b blk pp q r1 r2 ⊢ RoomBytes r1 (r2.toNat - r1.toNat) ∗
        anyHeap)
    (hPS : PSTransfer PS)
    (hpins : BoolPinsLaw (tierE W K I hI hN))
    (hrm : (rmIC (tierE W K I hI hN) nr).Meets 0 (Kraken.Labels.label! "ib_reduce_members"))
    (hir : (ConLecheX86.F2.Prove.F11.G2.isRecC (tierE W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hps : (passICE (tierE W K I hI hN) (envLinkE W) PRf PL PS np).Meets 0
      (Kraken.Labels.label! "ib_check_block_pass"))
    (htb : (tablesKW (tierE W K I hI hN) QV FA nt).Meets 0 (Kraken.Labels.label! "ib_block_tables"))
    (htl : (tailEC W K I hI hN PRf PL QV BK nl).Meets 0 (Kraken.Labels.label! "ib_check_block_tail"))
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) no).Meets 0 (Kraken.Labels.label! "ovl_pop_to")) :
    DoneRegion W K I hI hN QV BK FA PS nd :=
  fun hk a R ra t g =>
    r_doneF W K I hI hN QV BK FA PS nd hk nr np nt nl no hle PRf PL hPL hPRreg hPS hpins hrm hir hps htb htl hpop
      a R ra t g

theorem ib_check_block_meetsF {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block k) (na nr np nt nl no : Nat)
    (hle : na ≤ nd ∧ 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd)
    (PRf : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive)
    (hPL : ∀ st st' q, Store.Ext st st' → PL st q → PL st' q)
    (hPRreg : ∀ (Ex : ConLecheX86.Prove.Env.EnvImg) (st : Store) (R : RO) (b : Blk) (blk : List CInfoH)
      (pp : BitVec 64) (q : BlockPass) (r1 r2 : BitVec 64), PRf Ex st R b blk pp q r1 r2 ⊢ RoomBytes r1 (r2.toNat - r1.toNat) ∗
        anyHeap)
    (hPS : PSTransfer PS)
    (hpins : BoolPinsLaw (tierE W K I hI hN))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC (tierE W K I hI hN) na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnd : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hrm : (rmIC (tierE W K I hI hN) nr).Meets 0 (Kraken.Labels.label! "ib_reduce_members"))
    (hir : (ConLecheX86.F2.Prove.F11.G2.isRecC (tierE W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hps : (passICE (tierE W K I hI hN) (envLinkE W) PRf PL PS np).Meets 0
      (Kraken.Labels.label! "ib_check_block_pass"))
    (htb : (tablesKW (tierE W K I hI hN) QV FA nt).Meets 0 (Kraken.Labels.label! "ib_block_tables"))
    (htl : (tailEC W K I hI hN PRf PL QV BK nl).Meets 0 (Kraken.Labels.label! "ib_check_block_tail"))
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) no).Meets 0 (Kraken.Labels.label! "ovl_pop_to")) :
    (cbIC W K I hI hN QV BK FA PS nd).Meets 0 (Kraken.Labels.label! "ib_check_block") :=
  ib_check_block_meets_of W K I hI hN QV BK FA PS nd hk na hle.1 hle.2.2.2.2.2.2 hpins hal hnd
    (doneRegion_ofF W K I hI hN QV BK FA PS nd nr np nt nl no
      ⟨hle.2.1, hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2.1, hle.2.2.2.2.2.1, hle.2.2.2.2.2.2⟩
      PRf PL hPL hPRreg hPS hpins hrm hir hps htb htl hpop)

theorem ib_check_block_meets_passRecGF (FAp : FlagsView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block k) (na nr np nt nl no : Nat)
    (hle : na ≤ nd ∧ 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd)
    (PL : PassLive)
    (hPL : ∀ st st' q, Store.Ext st st' → PL st q → PL st' q)
    (hPS : PSTransfer PS)
    (hpins : BoolPinsLaw (tierE W K I hI hN))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC (tierE W K I hI hN) na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnd : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hrm : (rmIC (tierE W K I hI hN) nr).Meets 0 (Kraken.Labels.label! "ib_reduce_members"))
    (hir : (ConLecheX86.F2.Prove.F11.G2.isRecC (tierE W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hps : (passICE (tierE W K I hI hN) (envLinkE W) (PassRecG FAp) PL PS np).Meets 0
      (Kraken.Labels.label! "ib_check_block_pass"))
    (htb : (tablesKW (tierE W K I hI hN) QV FA nt).Meets 0 (Kraken.Labels.label! "ib_block_tables"))
    (htl : (tailEC W K I hI hN (PassRecG FAp) PL QV BK nl).Meets 0 (Kraken.Labels.label! "ib_check_block_tail"))
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) no).Meets 0 (Kraken.Labels.label! "ovl_pop_to")) :
    (cbIC W K I hI hN QV BK FA PS nd).Meets 0 (Kraken.Labels.label! "ib_check_block") :=
  ib_check_block_meetsF W K I hI hN QV BK FA PS nd hk na nr np nt nl no hle (PassRecG FAp) PL hPL
    (passRecG_roomPremise FAp) hPS hpins hal hnd hrm hir hps htb htl hpop

end TopF

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
