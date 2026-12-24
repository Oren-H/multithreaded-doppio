import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Head.KnotLaw
import ConLecheX86.F2.Compose.Supply.FsiBelowM
import ConLecheX86.F2.Compose.Supply.UnitCertM
import ConLecheX86.F2.Compose.Supply.StuckEtaM
import ConLecheX86.F2.Compose.Supply.StructEtaCertMDis
import ConLecheX86.F2.Compose.Supply.PartRecEtaCertM
import ConLecheX86.F2.Compose.Closed.RecEtaTeleOutMDis
import ConLecheX86.F2.Compose.Bridge.PrepareMajorOutM
import ConLecheX86.F2.Compose.Closed.BrdTopM
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.Hand.Lx.EnvFindPText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F7 (KnotBelow KnotMeets armC isPropC)
open ConLecheX86.F2.Compose.Supply.FsiBelowM

namespace ConLecheX86.F2.Compose.Supply.FsiBelowMDis

variable [XHost]

theorem envFindP_at_call [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (h : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version26.code) :
    ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) h
  exact ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p hk

theorem isPropTypeClosedM_holds [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    IsPropTypeClosedM := by
  intro V M k n hk hK
  obtain ⟨_, he⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
  exact ConLecheX86.F2.Compose.KnotM.is_prop_type_closedM M V.WL
    (fun m => ConLecheX86.F2.Compose.Closed.BrdTopM.flk_c3M M V he m) n hk hK

/-- **`f_si` with `oI` and `hpm` closed** with `is_prop_type_closedM`,
`structUnitCert_ofM`, `env_find_meets`, `env_find_table_meets`, `stuckIrrel_ofM`, `structEtaCert_c3M` and
`recEtaCert_c3M` given; relative to the rest, in its order. -/
theorem fsi_slotC3M_belowFree {IotaRecOutM2 : LMap → Views → Prop}
    (ctxOpen_c3M : CtxOpenC3M ConLecheX86.Text.Version26.rodata)
    (pairMemo_c3M : PairMemoC3M ConLecheX86.Text.Version26.rodata)
    (inst1K_c3M : Inst1KC3M ConLecheX86.Text.Version26.rodata)
    (instLPXK_c3M : InstLPXKC3M ConLecheX86.Text.Version26.rodata)
    (instRevRangeK_c3M : InstRevRangeKC3M ConLecheX86.Text.Version26.rodata)
    (iotaRec_c3M : IotaRecC3M ConLecheX86.Text.Version26.rodata IotaRecOutM2)
    (proofIrrel_c3M : ProofIrrelC3M ConLecheX86.Text.Version26.rodata)
    (iotaRecOutM_c3 : IotaRecOutMC3 ConLecheX86.Text.Version26.rodata IotaRecOutM2)
    (prepare_major_belowM : PrepareMajorBelowM ConLecheX86.Text.Version26.rodata)
    {M : LMap} {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    ∀ [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version26.fn.stuck_irrel k →
      KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (n + 1) →
      (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.stuckIrrelHF2
        n).Meets 0 (Kraken.Labels.label! "stuck_irrel") := by
  intro _ k n hk hB
  exact FsiBelowM.fsi_slotC3M_belowFree (ro := ConLecheX86.Text.Version26.rodata) (IotaRecOutM2 := IotaRecOutM2)
    isPropTypeClosedM_holds
    (fun V M => ConLecheX86.F2.Compose.structUnitCert_ofMV V M)
    ctxOpen_c3M pairMemo_c3M inst1K_c3M instLPXK_c3M instRevRangeK_c3M
    @envFindP_at_call
    @ConLecheX86.F2.Compose.Supply.PartStructEtaCertM.envFindTable_at_call
    (fun V M => ConLecheX86.F2.Compose.stuckIrrel_ofM M V.WL)
    iotaRec_c3M
    (fun M _ hM V hir n hB =>
      ConLecheX86.F2.Compose.Supply.PartRecEtaCertM.recEtaCert_c3M
        ConLecheX86.F2.Compose.RecEtaTeleMDis.recEtaTeleOut_c3M_closed
        (fun V r fe e m d f T => ConLecheX86.F2.Prove.F11.Strict.Defeq.st_recEtaTeleH (ConLecheX86.F2.Prove.Head.stKnot_Km V.L2 fe r e) e fe m d f T)
        M hM V hir n hB)
    (fun M _ hM V n hK => ConLecheX86.F2.Compose.Supply.StructEtaCertMDis.structEtaCert_c3M_closed M hM V n hK)
    proofIrrel_c3M iotaRecOutM_c3 prepare_major_belowM hM V n hk hB

end ConLecheX86.F2.Compose.Supply.FsiBelowMDis
