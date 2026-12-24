import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Supply.UwlSupply
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.F7Edges.F7Edges10UnfoldDefM
import ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis
import ConLecheX86.Hand.Compose.CtCalleesXC3Dis
import ConLecheX86.F2.Compose.Supply.WalkRangeM
import ConLecheX86.F2.Compose.Closed.StepSpine
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.F2.Prove.F5.MkAppNKText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Supply.UwlSupply

/-- **`unfold_whnf_c` over the code**, from `inst_lr`, `wm_core` and `whnf_core`. -/
theorem uwl_c3 [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (M : LMap) (V : Views)
    (K : EnvV → Nat → Bool → KnotH) {n nu nc : Nat} (h1 : 4096 ≤ nu) (h2 : nu ≤ 65536) (hnc : nc + 8 ≤ 2952)
    (hlr : (ConLecheX86.F2.Prove.F7.InstLr.instLrK (KView.withEnv (wholeKView M V.WL))).Meets 0 (Kraken.Labels.label! "inst_lr"))
    (hcore : (ConLecheX86.F2.Prove.Head.wmCoreC V.L2 (wholeKView M V.WL) K ConLecheX86.F2.Prove.Head.wmF nc n n).Meets 0 (Kraken.Labels.label! "wm_core"))
    (hwc : (whnfCoreC (KView.withEnv (wholeKView M V.WL)) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) :
    (Loop.uwlC (KView.withEnv (wholeKView M V.WL)) K (ConLecheX86.F2.Prove.Head.UWm V.L2) n nu).Meets 0 (Kraken.Labels.label! "unfold_whnf_c") := by
  obtain ⟨_, hku⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_unfold_def
  obtain ⟨_, hef⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, hkma⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  obtain ⟨_, hkapp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, hka3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, _, hcv, _⟩ := ConLecheX86.F2.Compose.Values.PartUnfoldDefM.unfoldDefOut_c3M' (V := V) M
    ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis.allF5_of_c3_holds (fun V => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V)
  have happ := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkapp
  exact uwl_whole M V.WL K hku (nd := 736) (nm := 32) h1 h2 hnc (by decide) (by decide) (ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p hef) hcv
    (ConLecheX86.F2.Compose.Closed.StepSpine.spine_fill_closed_c3 (ro := ConLecheX86.Text.Version26.rodata))
    (ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNK_of_native (W := wholeKView M V.WL) (dg := 0) hkma ConLecheX86.Prove.Store.storeT2_keep happ (by decide) (by decide))
    (ConLecheX86.F2.Compose.Supply.WalkRangeM.instRevRange_fieldM M V hka3 hkl3 hkp3 hkb3 hke3 hkj3 hkw3 736 hkir (by decide)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))
    (ConLecheX86.F2.Compose.Supply.WalkRangeM.instRevRangeC_fieldM M V hka3 hkl3 hkp3 hkb3 hke3 hkj3 hkw3 736 hkir (by decide))
    hlr happ hcore hwc

end ConLecheX86.F2.Compose.Supply.UwlSupply
