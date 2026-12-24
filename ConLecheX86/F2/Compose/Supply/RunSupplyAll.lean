import ConLecheX86.F2.Compose.Supply.RunSupply
import ConLecheX86.F2.Compose.Supply.RunSupplyKr
import ConLecheX86.F2.Compose.Supply.RunSupplyMk
import ConLecheX86.F2.Compose.Supply.RunSupplyNat
import ConLecheX86.F2.Compose.Supply.UnfoldDefSupply
import ConLecheX86.F2.Compose.Supply.ChainSupply
import ConLecheX86.F2.Compose.Supply.RunSupplyHotText

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk)
open ConLecheX86.F2.Prove.F7.InstLr (lrH)
open ConLecheX86.F2.Prove.Head
open ConLecheX86.F2.Compose.Bridge.RangeTabK (wmW)

namespace ConLecheX86.F2.Compose.Supply.RunSupply

/-- **What the regions of `wm_run` call.** -/
theorem runCallees_whole [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (M : LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) {n m : Nat} (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1))
    (hK : ∀ fe e, ConLecheX86.Prove.F11.ExtKeep.Knot.KnotKeepsX (KnotWc.Km V.L2 fe n e))
    (hpj : (wmProjC V.L2 (wholeKView M V.WL) (KnotWc.Km V.L2) wmF 0 n m).Meets 0 (Kraken.Labels.label! "wm_proj")) :
    RunCallees V.L2 (wholeStk M V.WL) (KnotWc.Km V.L2) wmF lrH (wmW M V.WL) n m where
  unf := unf_whole M V
  ask := fun _ _ => ⟨rfl, rfl⟩
  inst := fun ni => (ForceSupply.force_host M V.WL ni).2.1
  lv := lv_whole M V n
  app := RunSupplyMk.app_supply M V
  mkp := RunSupplyMk.mkp_supply M V
  core := (hb n (Nat.lt_succ_self n)).whnfCore
  nat := RunSupplyMk.nat_supply M hM V n hb
  unfold := by
    obtain ⟨_, p_ud⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_unfold_def
    obtain ⟨_, p_ef⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_env_find
    obtain ⟨_, p_ap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
    obtain ⟨nu, h, hud⟩ := UnfoldDefSupply.ud_callee M V.WL p_ud (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef) (cval_whole M V)
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap)
    exact ⟨nu, h, AsksWhole.unfold_of M V.WL nu hud⟩
  pk := RunSupplyKr.pk_supply M V lrH askRawM (hb n (Nat.lt_succ_self n)).whnfCore
  wget := RunSupplyKr.wget_supply M V
  wput := RunSupplyKr.wput_supply M V
  xput := RunSupplyKr.xput_supply M V
  proj := field_whole M hM V n
  wproj := hpj
  one := fun y _ => one_whole M hM V hb hK y
  hot := fun y _ => hot_text M V hb hK y
  hotFree := hotFree_whole M V
  chain := ChainSupply.chainGet_whole M V

end ConLecheX86.F2.Compose.Supply.RunSupply
