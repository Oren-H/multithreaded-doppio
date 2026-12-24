import ConLecheX86.F2.Compose.Supply.CtxSupply
import ConLecheX86.F2.Prove.View.CtxFreeM
import ConLecheX86.F2.Compose.Supply.KnotC3Kept
import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.KnotDB
import ConLecheX86.F2.Compose.Supply.FsiBelowMDis
import ConLecheX86.F2.Compose.Supply.RecEtaCertMDis
import ConLecheX86.F2.Compose.Supply.Stage4MDis
import ConLecheX86.Hand.Compose.Stage4MXDis
import ConLecheX86.Hand.Compose.ILPXNativeC3
import ConLecheX86.F2.Compose.Closed.NestKeepInst
import ConLecheX86.F2.Compose.Bridge.RangeKnotWM
import ConLecheX86.F2.Compose.Closed.HdbodyC3M
import ConLecheX86.F2.Compose.Closed.PartIotaRecM

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Supply.FsiBelowM

namespace ConLecheX86.F2.Compose.Closed.KnotSI

variable [XHost]

theorem inst1K_c3M_holds : Inst1KC3M ConLecheX86.Text.Version26.rodata := by
  intro _ M _ hM _ L _
  obtain ⟨_, hkir⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, hka3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM hM L
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) (dm := 16)
    (by simp only [ConLecheX86.Compose.Supply.cNeed]; omega)
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (fun st0 vi0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk hkir hka3 hkl3 hkp3 hkb3 hke3 hkj3 hkw3 vi0 st0 g dd)

theorem instLPXK_c3M_holds : InstLPXKC3M ConLecheX86.Text.Version26.rodata := by
  intro _ M _ L
  exact ConLecheX86.F2.Compose.Supply.Stage4MXDis.instLPXK_c3M_dis
    ConLecheX86.F2.Compose.Supply.ILPXNativeC3.ilpx_native_c3 M L (by decide)

theorem instRevRangeK_c3M_holds : InstRevRangeKC3M ConLecheX86.Text.Version26.rodata := by
  intro _ M _ L _
  obtain ⟨_, hkir⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, hka3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.RangeKnotWM.instRevRangeK_of_rangeCM M L
    (fun st0 i0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk hkir hka3 hkl3 hkp3 hkb3 hke3 hkj3 hkw3 i0 st0 g dd)
    ConLecheX86.Compose.Supply.cNeed (by simp only [ConLecheX86.Compose.Supply.cNeed]; omega)
    ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack

/-- `ctx_open` at every map, and the view free of what stands open. -/
theorem ctxOpen_c3M_holds : CtxOpenC3M ConLecheX86.Text.Version26.rodata := by
  intro _ M _ _ V
  exact ⟨ConLecheX86.F2.Prove.View.CtxFreeM.ctxFree_wholeM M V.WL, ConLecheX86.F2.Compose.Supply.CtxSupply.ctxOpen_c3M (V := V) M V.WL⟩

/-- The pair memo's `pm_get` and `pm_put` at every map. -/
theorem pairMemo_c3M_holds : PairMemoC3M ConLecheX86.Text.Version26.rodata := by
  intro _ M _ hM V
  obtain ⟨ng, np, _, hng, hnp, _, hpg, hpp, _⟩ := ConLecheX86.F2.Compose.Supply.KnotC3Kept.defeqOut_c3 M hM V
  exact ⟨ng, np, hng, hnp, hpg, hpp⟩

theorem iotaRec_c3M_holds :
    IotaRecC3M ConLecheX86.Text.Version26.rodata (fun M V => ConLecheX86.F2.Compose.IotaRecOutM M V) := by
  intro _ M V oI hpm
  exact ConLecheX86.F2.Compose.Supply.RecEtaCertMDis.iotaRec_c3M_closed M V oI hpm

theorem proofIrrel_c3M_holds : ProofIrrelC3M ConLecheX86.Text.Version26.rodata := by
  intro _ M _ _ V n hB
  exact ConLecheX86.F2.Compose.Closed.HdbodyC3M.proofIrrel_c3V (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) M V
    (fun m => ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M V.WL
      (ConLecheX86.F2.Compose.Closed.KnotDB.lvl_equiv_native_c3 V) m) n hB

theorem f_si_c3
    (iotaRecOutM_c3 : IotaRecOutMC3 ConLecheX86.Text.Version26.rodata (fun M V => ConLecheX86.F2.Compose.IotaRecOutM M V))
    (prepare_major_belowM : PrepareMajorBelowM ConLecheX86.Text.Version26.rodata) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version26.fn.stuck_irrel k →
      ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (n + 1) →
      (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0
        (Kraken.Labels.label! "stuck_irrel") := by
  intro M _ hM V _ k n hk hB
  exact ConLecheX86.F2.Compose.Supply.FsiBelowMDis.fsi_slotC3M_belowFree
    (IotaRecOutM2 := fun M V => ConLecheX86.F2.Compose.IotaRecOutM M V)
    ctxOpen_c3M_holds pairMemo_c3M_holds inst1K_c3M_holds instLPXK_c3M_holds instRevRangeK_c3M_holds iotaRec_c3M_holds proofIrrel_c3M_holds
    iotaRecOutM_c3 prepare_major_belowM hM V n hk hB

end ConLecheX86.F2.Compose.Closed.KnotSI
