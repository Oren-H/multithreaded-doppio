import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Bridge.AbsKnotM
import ConLecheX86.F2.Compose.Bridge.Abs1KI
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Closed.PartIotaRec
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views RecEtaTeleOut)

namespace ConLecheX86.F2.Compose.RecEtaTeleM

variable [XHost]

def RecEtaTeleOutM (M : LMap) (V : Views) : Prop :=
  ∃ nd : Nat, nd ≤ 65536 ∧
    (ConLecheX86.F2.Prove.F7.mkFVarK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") ∧
    (ConLecheX86.F2.Prove.F7.inst1K
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "inst1_m") ∧
    (ConLecheX86.F2.Prove.F7.mkAppK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "st_mk_app") ∧
    (ConLecheX86.F2.Prove.F7.abs1K
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "abs1") ∧
    (ConLecheX86.F2.Prove.F7.mkLamK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "st_mk_lam")

def Inst1KOfNativePlainM : Prop :=
  ∀ {M : LMap} {Lb : Nat}, M.Is Lb → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
    (∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        DeclWordOK2 σ.store x.img.us) →
    ∀ {dm nd : Nat} {entry : Int64}, 32 ≤ nd → 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
    (∀ (st0 : Store) (vi0 : StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C
        (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.freshT
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g) dm dd).Meets dd entry) →
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry

/-! ## The two lifts the producer writes inline, at the map -/

theorem inst1K_of_textsM (hL18M : Inst1KOfNativePlainM) (M : LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {kim kap kla kpi kbv kle kpr kwr : Nat}
    (p_im : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m kim)
    (p_ap : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app kap)
    (p_la : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kla)
    (p_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kpi)
    (p_bv : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kbv)
    (p_le : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let kle)
    (p_pr : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kpr)
    (p_wr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) (nd : Nat) (h32 : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
  hL18M hM L (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) h32
    ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack
    (fun st0 vi0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk p_im p_ap p_la p_pi p_bv p_le p_pr p_wr vi0 st0 g dd)

/-- **`abs1` at the map's view, from the pinned text**. -/
theorem abs1_supplyM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {k : Nat} (nd : Nat)
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.abs_range k) (h32 : 32 ≤ nd)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (ConLecheX86.F2.Prove.F7.Infer.abs1I (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "abs1") :=
  ConLecheX86.F2.Compose.Bridge.AbsKnotM.abs1I_of_nativeM M L h32
    ConLecheX86.F2.Compose.Supply.Abs.dm0_slack48
    (fun st0 vi0 dd =>
      ConLecheX86.F2.Compose.Supply.Abs.abs1_native hk hap hla hpi hbv hle hpr hwr st0 vi0 dd)

theorem recEtaTeleOut_c3M
    [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hL18M : Inst1KOfNativePlainM) (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    RecEtaTeleOutM M V := by
  obtain ⟨_, p_fv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.fv
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.gf
  obtain ⟨_, p_ap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.ap
  obtain ⟨_, p_la⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.la
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.pi
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.bv
  obtain ⟨_, p_le⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.le
  obtain ⟨_, p_pr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.pr
  obtain ⟨_, p_wr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.wr
  obtain ⟨_, p_im⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3.im
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_abs_range
  exact ⟨65536, by omega,
    ConLecheX86.F2.Compose.Bridge.MakerKnotM.mkFVarK_of_mkFVarCM M V.WL
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 p_fv p_gf) 65536,
    inst1K_of_textsM hL18M M hM V.WL p_im p_ap p_la p_pi p_bv p_le p_pr p_wr 65536 (by omega),
    ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M V.WL
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap) 65536,
    ConLecheX86.F2.Compose.Bridge.Abs1KI.abs1K_of_abs1I
      ConLecheX86.F2.Prove.Walk.abs1W_policy_indep
      (abs1_supplyM M V.WL 65536 hk (by omega) p_ap p_la p_pi p_bv p_le p_pr p_wr),
    ConLecheX86.F2.Compose.Bridge.MakerAppM.mkLamK_of_mkLamCM M V.WL
      (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_la) 65536⟩

end ConLecheX86.F2.Compose.RecEtaTeleM
