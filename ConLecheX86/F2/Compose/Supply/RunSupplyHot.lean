import ConLecheX86.F2.Compose.Supply.WmHeadSupply
import ConLecheX86.F2.Compose.Bridge.KeptWant
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Compose.Bridge.RangeTabK
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Prove.Kept.LmPut
import ConLecheX86.F2.Prove.Head.HotHeadLam
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.Head.KnotLaw
import ConLecheX86.F2.Prove.Head.RegRecrMakeBase

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.Prove.F11.ExtKeep.Knot (KnotKeepsX)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk)
open ConLecheX86.F2.Prove.Head
open ConLecheX86.F2.Compose.Bridge.RangeTabK (wmW)

namespace ConLecheX86.F2.Compose.Supply.RunSupply

local notation "CODE" => ConLecheX86.Text.Version26.code
local notation "RO" => ConLecheX86.Text.Version26.rodata

/-- The table of the heads that come back is none of the numbered walk's. -/
theorem hotFree_whole [XHost] (M : LMap) (V : ConLecheX86.F2.Compose.Views) : HotFree (wholeStk M V.WL) (wmW M V.WL) := fun _ _ => ⟨rfl, rfl⟩

variable [XHost] [HostOf CODE RO] (M : LMap) (V : ConLecheX86.F2.Compose.Views)

/-- `kr_x_put` at the memo of the head forms. -/
theorem wantPut_whole : (ConLecheX86.F2.Prove.F7.Infer.Entry.wantPutK (KView.withEnv (wholeKView M V.WL)) 72).Meets 0 (Kraken.Labels.label! "kr_x_put") := by
  obtain ⟨_, p_xp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, p_kf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p_rw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  obtain ⟨_, p_lp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_lm_put
  exact ConLecheX86.F2.Compose.Bridge.Kept.wantPutK_of_meets (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
    (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL) (Nat.le_refl 72)
    (ConLecheX86.F2.Prove.Kept.XPut.kr_x_put_closed_N p_xp p_kf p_rw
      (X86WP.Mech.Contract.Meets.mono_room (ConLecheX86.F2.Prove.Kept.LmPut.lm_put_meets_f2 p_lp) (Nat.zero_le _) (by omega))
      (ConLecheX86.F2.Compose.F8.f8_far_x (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3))

/-- `mk_app_n` in the knot form of the unfolding. -/
theorem apps_whole : (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK (KView.withEnv (wholeKView M V.WL)) 32).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  obtain ⟨_, p_ma⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  exact ConLecheX86.F2.Compose.F7Edges10.unfoldDef_mkAppN_edgeM (ro := RO) (ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis.allF5_of_c3_holds RO V) M p_ma (Nat.le_refl 32)

omit [XHost] [HostOf CODE RO] in
/-- A call of the knot leaves alone what is open below. -/
theorem km_st (L2 : Lim2) (fe : EnvV) (n : Nat) (e : Bool) : KnotSt (KnotWc.Km L2 fe n e) :=
  have h := ConLecheX86.F2.Prove.F11.Strict.Knot.st_knotH L2 fe (stBodies_Km L2 fe) n e
  ⟨h.whnfCore, h.whnf, h.infer, h.inferIO, h.defeq, h.defeqE⟩

theorem hot_whole {n k : Nat} (p : XInfixAt WmHead.code k) (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1))
    (hK : ∀ fe e, KnotKeepsX (KnotWc.Km V.L2 fe n e)) (y : KArgs (KView.withEnv (wholeKView M V.WL)) RunA) :
    HotCallees (wholeKView M V.WL) (KnotWc.Km V.L2) wmF n y where
  apps := ⟨32, by unfold cStackSlack; omega, apps_whole M V⟩
  appsF := fun _ _ => rfl
  head := WmHeadSupply.HeadCallees.meets M V (WmHeadSupply.headCallees_whole M V (hb n (Nat.lt_succ_self n))) p
    (fun fe e => km_st V.L2 fe n e)
  headF := fun _ _ _ => rfl
  headL := fun hk hwf hr => wmHead_lam (hK _ _) hk hwf hr
  put := ⟨72, by unfold cStackSlack; omega, wantPut_whole M V⟩
  putF := fun _ _ => rfl

end ConLecheX86.F2.Compose.Supply.RunSupply
