import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Prove.Head.KnotKeepsKm
import ConLecheX86.Prove.F11.BelowKeep.One
import ConLecheX86.Hand.F2.Compose.BelowTop.HCBR
import ConLecheX86.Hand.Prove.F11.CcvAtKeepR2

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

theorem keepsExtTop_T0 [XHost] (L2 : Lim2) :
    ConLecheX86.Prove.F11.BelowKeep.TierLaw.KeepsExtTopF2 (T0R L2) :=
  ConLecheX86.Prove.F11.BelowKeep.TierLaw.keepsExtTop_of_knotHF2 L2 (B := knotBodiesF2 L2) (fun _ _ _ => rfl)
    (fun fe => bodiesKeepX_of (ConLecheX86.F2.Prove.Head.bodiesKeepX_Km L2 fe))
    (fun fe cv a b c σ v σ' h =>
      ConLecheX86.Prove.F11.BelowKeep.TierLaw.ccvAt_extTop_knotCoreF2R L2 (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
        (fun fe => knotKeepsX_iff.2 (ConLecheX86.F2.Prove.Head.knotKeepsX_Km L2 fe knotFuel false)) fe cv a b c σ v σ' h)

theorem leaves_T0 [XHost] : ∀ L2 : Lim2, ConLecheX86.F2.Compose.BelowTop.Leaves (T0R L2) := fun L2 =>
  have hT := keepsExtTop_T0 L2
  { checkBlockDelta_ofF2 := IndRoute.dkx_checkBlockDelta_ofF2 (T0R L2)
    reduceMembersF2 := Drv.DeclKeepRM.dkx_reduceMembersF2 (T0R L2) hT
    blockTablesF2 := Drv.BlockTablesKeep.dkx_blockTablesF2 (T0R L2)
    checkBlockIndsF2 := IndRoute.dkx_checkBlockIndsF2 (T0R L2) hT
    checkBlockCtorsF2 := Shared.dkx_checkBlockCtorsF2 (T0R L2) hT
    blockNestCtxMkF2 := Drv.DeclKeepNCMk.dkx_blockNestCtxMkF2 (T0R L2)
    checkBlockClassesF2 := ClassWalk.dkx_checkBlockClassesF2 (T0R L2) hT
    classSeedsF2 := Replace.dkx_classSeedsF2 (T0R L2)
    nestSeedsF2 := NestWalk.dkx_nestSeedsF2 (T0R L2) hT
    nestUniformF2 := PosWalk.dkx_nestUniformF2 (T0R L2) (NestWalk.dkx_nestCanonCrestF2 (T0R L2))
    nestRootF2 := PosWalk.dkx_nestRootF2 (T0R L2)
      (fun mode fe ctx root fuel prog hi us ds names holes cs ns outs =>
        NestWalk.dkx_nestCtorsF2 (T0R L2) hT mode fe ctx root fuel cs prog hi us ds names holes ns outs)
    zeroLevelF2 := IotaRead.dkr_zeroLevelF2 (T0R L2)
    lvlEq := IotaRead.dkr_lvlEqQF2 (T0R L2)
    checkAbsCtorSortsAllF2 := PosWalk.dkx_checkAbsCtorSortsAllF2 (T0R L2) hT
    blockIsRec := Drv.DeclKeep.dkx_blockIsRecF2 (T0R L2)
    blockFlagsCheck := Drv.DeclKeep.dkx_blockFlagsCheckF2 (T0R L2)
    bumpLGenN := IndRoute.dkx_bumpLGenNF2 (T0R L2)
    openPisAtFvarsFF2 := Shared.dkx_openPisAtFvarsFF2 (T0R L2)
    checkStructFieldSortsIF2 := Shared.dkx_checkStructFieldSortsIF2 (T0R L2) hT
    checkStructProjTableF2 := Drv.StructProjTableDeclKeep.dkx_checkStructProjTableF2 (T0R L2)
    genRecCheckF2 := IndRoute.dkx_genRecCheckF2 (T0R L2) hT
    classesCtorsF2 := Drv.DeclKeepCC.dkx_classesCtorsF2 (T0R L2) hT
    prefixBinders_closedF2 := Drv.DeclKeepPBClose.dkx_prefixBinders_closedF2 (T0R L2)
    classRecTysOkF2 := Drv.DeclKeepCRTClose.dkx_classRecTysOk'F2 (T0R L2) hT
    classRecsRulesOkF2 := Drv.ClassRecsRulesDeclKeep.dkx_classRecsRulesOkF2 (T0R L2) hT
    allLevelParamsDefined := Shared.dkx_allLevelParamsDefinedF2 (T0R L2)
    constsResolveFFastF2 := Shared.dkx_constsResolveFFastF2 (T0R L2)
    classGenRuleF2 := Drv.ClassGenRuleDeclKeep.dkx_classGenRuleF2 (T0R L2)
    streamRecCheckF2 := Drv.StreamRecKeep.dkx_streamRecCheckF2 (T0R L2) hT }

end ConLecheX86.F2.Compose.BelowTop.DeclStep
