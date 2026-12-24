import ConLecheX86.F2.Prove.Head.RunC
import ConLecheX86.F2.Prove.Head.Rounds
import ConLecheX86.F2.Prove.Head.Ends
import ConLecheX86.F2.Prove.Head.OldR
import ConLecheX86.F2.Prove.Head.RetR
import ConLecheX86.F2.Prove.Head.CoreEnd
import ConLecheX86.F2.Prove.Head.ArmAppMeets
import ConLecheX86.F2.Prove.Head.ArmLappMeets
import ConLecheX86.F2.Prove.Head.ArmBvar
import ConLecheX86.F2.Prove.Head.ArmLamLet
import ConLecheX86.F2.Prove.Head.LamLetL
import ConLecheX86.F2.Prove.Head.Ldisp
import ConLecheX86.F2.Prove.Head.Lconv
import ConLecheX86.F2.Prove.Head.RegConst
import ConLecheX86.F2.Prove.Head.RegRecr
import ConLecheX86.F2.Prove.Head.Unfold
import ConLecheX86.F2.Prove.Head.RProjOpen
import ConLecheX86.F2.Prove.Head.RPk
import ConLecheX86.F2.Prove.Head.RCtor
import ConLecheX86.F2.Prove.Head.RFrStop
import ConLecheX86.F2.Prove.Head.RFrHand
import ConLecheX86.F2.Prove.Head.FrLaws
import ConLecheX86.F2.Prove.Head.FallsC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

section

variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
  (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (wm : WMem (KView.withEnv W))

/-- The environment `fe` stands in some image: what the laws of the levels' walk need of the table (a name of it is none of the overlay's). -/
def Repd (W : KView) (fe : EnvV) : Prop := ∃ (x : KImg (KView.withEnv W)) (σ : RState), KRep (KView.withEnv W) fe x σ

/-- **What the regions ask of the model**: its steps keep `Safe` and fall, at every state behind the start; the machine's functions are the ones over `lr`. -/
structure RunFns (n m : Nat) : Prop where
  keeps : ∀ y : KArgs (KView.withEnv W) RunA, y.a.m = m → Repd W y.fe → StepKeeps L (runP K C n y)
  falls : ∀ y : KArgs (KView.withEnv W) RunA, y.a.m = m → Repd W y.fe → StepFalls L (runP K C n y)
  fi : ForceInst C lr
  lrOK : ∀ fe : EnvV, LrOK (LvS fe) (lr fe)
  lvOK : ∀ (fe : EnvV) (e : Bool), Repd W fe → POpen.LvOK fe (C fe e (K fe n e)).lv

/-- **The routines that the regions call**, each at its contract. -/
structure RunCallees (n m : Nat) : Prop where
  unf : UnfoldOK hs C wm
  ask : AskFree hs wm
  inst : ∀ ni, (instC GdS LvS lr (KView.withEnv W) wm ni).Meets 0 (Kraken.Labels.label! "wm_inst")
  lv : ∀ e : Bool, (lvC (KView.withEnv W) (fun fe => (C fe e (K fe n e)).lv) n).Meets 0 (Kraken.Labels.label! "wm_lv")
  app : ∃ nd, nd + 48 ≤ cStackSlack ∧ (mkAppQ (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_app")
  mkp : ∃ nd, nd + 48 ≤ cStackSlack ∧ (mkProjK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")
  core : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")
  nat : ∃ nr, nr + 48 ≤ cStackSlack ∧ (ConLecheX86.F2.Prove.F7.Whnf.rnC (KView.withEnv W) K nr n).Meets 0 (Kraken.Labels.label! "reduce_nat")
  unfold : ∃ nu, nu + 48 ≤ cStackSlack ∧ (ConLecheX86.F2.Prove.F7.Whnf.udC (KView.withEnv W) nu).Meets 0 (Kraken.Labels.label! "unfold_def")
  pk : ∃ ns, PkCallees W K C n ns
  wget : ∃ ng, ng + 48 ≤ cStackSlack ∧ (pgetC W ng).Meets 0 (Kraken.Labels.label! "kr_wcore_get")
  wput : ∃ np, np + 48 ≤ cStackSlack ∧ (pputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")
  xput : ∃ np, np + 48 ≤ cStackSlack ∧
    (Whnf.putC (KView.withEnv W) (fun fe e => putUMF2 L fe e .whnf) np).Meets 0 (Kraken.Labels.label! "kr_x_put")
  proj : (rpC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "reduce_proj")
  wproj : (wmProjC L W K C 0 n m).Meets 0 (Kraken.Labels.label! "wm_proj")
  one : ∀ y : KArgs (KView.withEnv W) RunA, y.a.m = m → Callees W K C lr wm n y
  /-- the making of a head form -/
  hot : ∀ y : KArgs (KView.withEnv W) RunA, y.a.m = m → HotCallees W K C n y
  hotFree : HotFree hs wm
  /-- a kept head form asked for -/
  chain : ChainGet W

variable {L hs K C lr wm}

/-- A head without an arm of its own behind `wm_run__disp` is no cut. -/
theorem r_noarm {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
    {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop} {v : NodeE} (hv : armed false v = false) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.arm false v g) := by
  intro s hpre
  exact absurd (hpre.2.2.symm.trans hv) (by decide)

/-- A region may use that its environment has an image: every cut says so. -/
theorem region_repd {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
    {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop} {c : Cut W}
    (h : Repd W y.fe → (cuts L hs K C wm n y R ra t b M).Region post c) : (cuts L hs K C wm n y R ra t b M).Region post c := by
  intro s hpre
  have hr : Repd W y.fe := by
    cases c with
    | lab l g => exact ⟨g.x, g.σ, (show Facts L hs K C wm n y t b M l g s from hpre).rep⟩
    | arm lv v g => exact ⟨g.x, g.σ, (show Facts L hs K C wm n y t b M (armL lv) g s from hpre.1).rep⟩
  exact h hr s hpre

/-- **All the regions of `wm_run`.** -/
theorem regions {k : Nat} (hk : XInfixAt code_wm_run k) {n m : Nat} (F : RunFns L (W := W) K C lr n m) (H : RunCallees L hs K C lr wm n m) :
    Regions L hs K C wm n m := by
  intro y R ra t b M post hm hsn hend hret c
  refine region_repd fun hr => ?_
  have keeps : StepKeeps L (runP K C n y) := F.keeps y hm hr
  have falls : StepFalls L (runP K C n y) := F.falls y hm hr
  have hni : ∀ r : BitVec 64, r.toNat ≤ 2 ^ 64 := fun r => Nat.le_of_lt r.isLt
  obtain ⟨nd, hnd, happ⟩ := H.app
  obtain ⟨nr, hnr, hrn⟩ := H.nat
  obtain ⟨nu, hnu, hud⟩ := H.unfold
  obtain ⟨np, hnp, hput⟩ := H.wput
  obtain ⟨npu, hnpu, hxput⟩ := H.xput
  have one := H.one y hm
  have hopen : OpenRuns L hs K C wm n y R ra t b M post :=
    open_runs hk (lr := lr) ⟨H.lv y.e, F.lvOK y.fe y.e hr, H.inst, fun A t e => congrFun (congrFun (congrFun (F.fi.inst y.fe y.e _) A) t) e, F.lrOK y.fe, H.mkp, H.wget⟩
      keeps falls hend
  match c with
  | .lab .round g => exact r_round hk keeps falls hend g
  | .lab .disp g => exact r_disp hk keeps falls g
  | .lab .ldisp g => exact r_ldisp hk g
  | .lab .clink g => exact clink_region hk keeps falls H.unf hend g
  | .lab .lim g => exact lim_region hk keeps falls H.unf hend g
  | .lab .recr g => exact recr_region (H.hot y hm) H.hotFree H.chain hk keeps falls one post hend g
  | .lab .ctor g => exact lab_ctor hk keeps falls ⟨H.core, ⟨np, hnp, hput⟩, one.force, one.forceF, F.lrOK y.fe⟩ hend hsn g
  | .lab .pk g =>
    obtain ⟨ns, hpk⟩ := H.pk
    obtain ⟨ng, hng, hget⟩ := H.wget
    exact lab_pk hk keeps falls hpk hget hng hend g
  | .lab .stop g => exact r_stop hk keeps falls hend F.fi (F.lrOK y.fe) (H.inst (2 ^ 64)) hni g
  | .lab .stopT g => exact r_stopT hk keeps falls hend F.fi (F.lrOK y.fe) (one.force (2 ^ 64)) hni hnd happ g
  | .lab .hand g => exact r_hand hk keeps falls hend F.fi (F.lrOK y.fe) (H.inst (2 ^ 64)) hni g
  | .lab .handT g => exact r_handT hk keeps falls hend F.fi (F.lrOK y.fe) (one.force (2 ^ 64)) hni hnd happ (core_end_runs hk keeps falls hend hret H.core) g
  | .lab .old g => exact r_old hk keeps falls hend H.core hnr hnu hrn hud g
  | .lab .again g => exact r_again hk keeps falls g
  | .lab .frStop g => exact lab_frStop hk keeps falls hxput hnpu H.proj hput hnp hend g
  | .lab .frHand g => exact lab_frHand hk (frKeeps L _) (fun h1 h2 h3 h4 => frFalls h1 h2 h3 h4) (hm ▸ H.wproj) hput hnp hend g
  | .lab (.ret f) g => exact r_ret hk hret f g
  | .arm false (.app f x) g => exact ArmApp.arm_app hk keeps falls hend F.fi (F.lrOK y.fe) (H.inst (2 ^ 64)) hni f x g
  | .arm false (.const c us) g => exact r_const hk keeps falls one H.ask post hend c us g
  | .arm false (.lam ty bd) g => exact ArmLam.arm_lam hk keeps falls ty bd
  | .arm false (.proj S i x) g => exact arm_proj L hs K C wm hk keeps falls hopen S i x g
  | .arm false (.bvar j) g => exact ArmBvar.arm_bvar hk keeps falls false j g
  | .arm false (.letE ty v bd) g => exact ArmLam.arm_let hk keeps falls ty v bd
  | .arm false (.forallE ..) g => exact r_noarm rfl g
  | .arm false (.sort ..) g => exact r_noarm rfl g
  | .arm false (.fvar ..) g => exact r_noarm rfl g
  | .arm false (.natLit ..) g => exact r_noarm rfl g
  | .arm false (.strLit ..) g => exact r_noarm rfl g
  | .arm true v g =>
    match v with
    | .app f x => exact ArmLapp.arm_lapp hk keeps falls hend (H.lv y.e) f x g
    | .lam ty bd => exact LamL.arm_llam hk keeps falls hend (H.lv y.e) ty bd
    | .letE ty v bd => exact LamL.arm_llet hk keeps falls hend (H.lv y.e) ty v bd
    | .bvar j => exact ArmBvar.arm_bvar hk keeps falls true j g
    | .const .. => exact r_lconv hk keeps falls hend (H.lv y.e) g _ (by simp) (by simp) (by simp) (by simp)
    | .proj .. => exact r_lconv hk keeps falls hend (H.lv y.e) g _ (by simp) (by simp) (by simp) (by simp)
    | .forallE .. => exact r_lconv hk keeps falls hend (H.lv y.e) g _ (by simp) (by simp) (by simp) (by simp)
    | .sort .. => exact r_lconv hk keeps falls hend (H.lv y.e) g _ (by simp) (by simp) (by simp) (by simp)
    | .fvar .. => exact r_lconv hk keeps falls hend (H.lv y.e) g _ (by simp) (by simp) (by simp) (by simp)
    | .natLit .. => exact r_lconv hk keeps falls hend (H.lv y.e) g _ (by simp) (by simp) (by simp) (by simp)
    | .strLit .. => exact r_lconv hk keeps falls hend (H.lv y.e) g _ (by simp) (by simp) (by simp) (by simp)

end

end ConLecheX86.F2.Prove.Head
