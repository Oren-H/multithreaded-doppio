import ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis
import ConLecheX86.Hand.Compose.CtCalleesXC3Dis
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.F7Edges.F7Edges10UnfoldDefM
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.Head.NameWhole
import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.F2.Compose.Supply.CtxSupply
import ConLecheX86.F2.Compose.Supply.WalkRangeM
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Prove.View.CtxFreeM
import ConLecheX86.F2.Prove.F5.MkAppNKText
import ConLecheX86.F2.Prove.Head.WmHead

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView)
open ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Compose.Supply.WmHeadSupply

local notation "CODE" => ConLecheX86.Text.Version26.code
local notation "RO" => ConLecheX86.Text.Version26.rodata

/-- **What `wm_head` calls and reads**, at the rank `n`. -/
structure HeadCallees [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat) (n : Nat) : Prop where
  knot : KnotMeets (KView.withEnv W) K n
  range : (instRevRangeCK (KView.withEnv W) 65536).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")
  opens : (ctxOpenC (KView.withEnv W) 65536).Meets 0 (Kraken.Labels.label! "ctx_open")
  closes : (ctxCloseC (KView.withEnv W) 65536).Meets 0 (Kraken.Labels.label! "ctx_close")
  val : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at")
  appn : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W 65536).Meets 0 (Kraken.Labels.label! "mk_app_n")
  lam : (mkLamK (KView.withEnv W) 65536).Meets 0 (Kraken.Labels.label! "st_mk_lam")
  free : CtxFree (KView.withEnv W)
  numOK : WmHead.NumOK W num

variable [XHost] [HostOf CODE RO] (M : LMap) (V : ConLecheX86.F2.Compose.Views)

/-- `const_val_at` at the whole view. -/
theorem cval_whole : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv (wholeKView M V.WL))).Meets 0 (Kraken.Labels.label! "const_val_at") := by
  obtain ⟨_, p_cv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_val_at
  exact ConLecheX86.F2.Compose.F7Edges10.constValAtK_of_allF5M (ro := RO) (ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis.allF5_of_c3_holds RO V) M
    (fun i0 => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V i0) p_cv

/-- **`wm_head`'s callees at the whole view.** -/
theorem headCallees_whole {n : Nat} (hk : KnotMeets (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) n) :
    HeadCallees (wholeKView M V.WL) (KnotWc.Km V.L2) numH n := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of RO
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of RO
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_prj⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ww⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_ir⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, p_ma⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  exact
    { knot := hk
      range := ConLecheX86.F2.Compose.Bridge.RangeKnotWM.instRevRangeCK_of_rangeShCM M V.WL
        (fun st0 i0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeShM_wk p_ir p_app p_lam p_pi p_bv p_let p_prj p_ww i0 st0 g dd)
        65536 (by omega) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack
      opens := ConLecheX86.F2.Compose.Supply.CtxSupply.ctxOpen_c3N (V := V) (by omega) M V.WL
      closes := ConLecheX86.F2.Compose.Supply.CtxSupply.ctxClose_c3N (V := V) (by omega) M V.WL
      val := cval_whole M V
      appn := ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNK_of_native p_ma (W := wholeKView M V.WL) (nm := 65536) (dg := 0) ConLecheX86.Prove.Store.storeT2_keep
        (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_app) (by omega) (by omega)
      lam := ConLecheX86.F2.Compose.Bridge.MakerAppM.mkLamK_of_mkLamCM M V.WL (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_lam) 65536
      free := ConLecheX86.F2.Prove.View.CtxFreeM.ctxFree_wholeM M V.WL
      numOK := fun hr c v hn => ((name_whole M V.WL hr).2.2 c v hn).2 }

omit [HostOf CODE RO] in
/-- **`wm_head` at the rank `n`**, from its callees; `hSt`: a call of the knot leaves alone what is open below. -/
theorem HeadCallees.meets {n k : Nat} (h : HeadCallees (wholeKView M V.WL) (KnotWc.Km V.L2) numH n) (p : XInfixAt WmHead.code k) (hSt : ∀ fe e, KnotSt (KnotWc.Km V.L2 fe n e)) :
    (WmHead.wmHeadC (wholeKView M V.WL) (KnotWc.Km V.L2) numH n).Meets 0 (Kraken.Labels.label! "wm_head") :=
  WmHead.wmHead_meets (nir := 65536) (nfv := 65536) (nab := 65536) (nlm := 65536) (nma := 65536) p (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) h.knot h.free hSt h.numOK (by decide) (by decide) (by decide) (by decide) (by decide)
    h.range h.opens h.closes h.lam h.appn h.val

end ConLecheX86.F2.Compose.Supply.WmHeadSupply
