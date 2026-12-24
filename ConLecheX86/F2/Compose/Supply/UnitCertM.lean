import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.UnitLikeStruct
import ConLecheX86.Hand.Lx.KIlpX
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.F2.Prove.F7.UnitLikeLoop
import ConLecheX86.F2.Prove.F7.StructUnitCert
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.Compose.Supply.PartLeaf
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.StructUnitCertText
import ConLecheX86.F2.Prove.F7.UnitLikeLoopText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose.Supply (cNeed cNeed_le)

namespace ConLecheX86.F2.Compose

variable [XHost]

/-- **`unit_like_struct` at `KV M L`, at one fuel**, from the loop at the same fuel. -/
theorem unitLikeStruct_ofM {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.unit_like_loop k) (n f : Nat)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n)
    (hef : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hV : ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L))
    (hfv : (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hilp : (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) 48).Meets 0
      (Kraken.Labels.label! "inst_lparams_x"))
    (hirr : (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hip : (ConLecheX86.F2.Prove.F7.isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0
      (Kraken.Labels.label! "is_prop_type"))
    (hul : (ConLecheX86.F2.Prove.F7.unitLikeLoopC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n f).Meets 0
      (Kraken.Labels.label! "unit_like_loop")) :
    (ConLecheX86.F2.Prove.F7.unitLikeStructC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n f).Meets 0
      (Kraken.Labels.label! "unit_like_struct") :=
  ConLecheX86.F2.Prove.F7.UnitLikeStruct.unit_like_struct_meets
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
    hk n f cNeed cNeed_le 48 (by decide) hK hef heft hV hfv hin hilp hirr hsl hsf hip hul

/-- **`unit_like_loop` at `KV M L`, at EVERY fuel**, by strong induction on the fuel: the loop at `f` asks the
struct at every `f' < f`, and the struct at `f'` asks the loop at `f'`, which the induction hypothesis gives. -/
theorem unitLikeLoop_ofM {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.unit_like_loop k) (n : Nat)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n)
    {ng : Nat} (hng : ng + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpg : (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    {np : Nat} (hnp : np + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpp : (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hef : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hV : ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L))
    (hfv : (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hilp : (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) 48).Meets 0
      (Kraken.Labels.label! "inst_lparams_x"))
    (hirr : (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hip : (ConLecheX86.F2.Prove.F7.isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0
      (Kraken.Labels.label! "is_prop_type"))
    (f : Nat) :
    (ConLecheX86.F2.Prove.F7.unitLikeLoopC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n f).Meets 0
      (Kraken.Labels.label! "unit_like_loop") := by
  refine Nat.strongRecOn (motive := fun f =>
    (ConLecheX86.F2.Prove.F7.unitLikeLoopC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n f).Meets 0
      (Kraken.Labels.label! "unit_like_loop")) f ?_
  intro f ih
  exact ConLecheX86.F2.Prove.F7.UnitLikeLoop.unit_like_loop_meets
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
    hk n f cNeed cNeed_le hng hpg hnp hpp hK hV hfv hin
    (fun f' hf' => unitLikeStruct_ofM M L hk n f' hK hef heft hV hfv hin hilp hirr hsl hsf hip (ih f' hf'))

/-- **The arm at one rank**: `struct_unit_cert_meets` with the loop at `ConLeche.unitLikeFuel`. -/
theorem structUnitCert_ofM {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {k kl : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.struct_unit_cert k)
    (hkl : XInfixAt ConLecheX86.Text.Version30.fn.unit_like_loop kl) (n : Nat)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n)
    {ng : Nat} (hng : ng + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpg : (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    {np : Nat} (hnp : np + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpp : (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hef : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hV : ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L))
    (hfv : (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hilp : (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) 48).Meets 0
      (Kraken.Labels.label! "inst_lparams_x"))
    (hirr : (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hip : (ConLecheX86.F2.Prove.F7.isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0
      (Kraken.Labels.label! "is_prop_type")) :
    (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Model.M3c.structUnitCertHF2 n).Meets 0
      (Kraken.Labels.label! "struct_unit_cert") :=
  ConLecheX86.F2.Prove.F7.StructUnitCert.struct_unit_cert_meets
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) hk n hK
    (unitLikeLoop_ofM M L hkl n hK hng hpg hnp hpp hef heft hV hfv hin hilp hirr hsl hsf hip ConLeche.unitLikeFuel)

theorem structUnitCert_ofMV (V : ConLecheX86.F2.Compose.Views) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {k kl : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.struct_unit_cert k)
    (hkl : XInfixAt ConLecheX86.Text.Version30.fn.unit_like_loop kl) (n : Nat)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot n)
    {ng : Nat} (hng : ng + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpg : (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    {np : Nat} (hnp : np + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpp : (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hef : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hV : ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL))
    (hfv : (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) cNeed).Meets 0
      (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hilp : (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 48).Meets 0
      (Kraken.Labels.label! "inst_lparams_x"))
    (hirr : (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
      cNeed).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hip : (ConLecheX86.F2.Prove.F7.isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "is_prop_type")) :
    (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot
      ConLecheX86.Model.M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert") :=
  structUnitCert_ofM (L2 := V.L2) M V.WL hk hkl n hK hng hpg hnp hpp hef heft hV hfv hin hilp hirr hsl hsf hip

end ConLecheX86.F2.Compose

/-! ## Axiom guards -/
