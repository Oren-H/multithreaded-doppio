import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.Inst1KnotM
import ConLecheX86.F2.Compose.Bridge.SFitWhole
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Closed.st_mk_lam
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt mapAtOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.Model (knotFuel Lim2)

namespace ConLecheX86.F2.Compose.Supply.FrmAt

/-- **`infer` at the map tier at the checker's rank**: `ib_reduce_members_atM`'s `c_infer`, from the knot value. -/
theorem infer_atM (P : MapAt) (n : Nat)
    (knotFns_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F7.inferC
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).K
        ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "infer") := by
  intro _ _
  exact ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop P.M (viewsAt P.M P.Lw P.is n).WL (knotFns_at P n)

/-- **`defeq` at the map tier at the checker's rank**: `ib_reduce_members_atM`'s `hdq`. -/
theorem defeq_atM (P : MapAt) (n : Nat)
    (knotFns_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F7.defeqC
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).K
        ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "defeq") := by
  intro _ _
  exact ConLecheX86.F2.Compose.KnotM.defeq_at_fuelTop P.M (viewsAt P.M P.Lw P.is n).WL (knotFns_at P n)

theorem ensureSort_atM (P : MapAt) (n : Nat)
    (knotFns_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F9.ESort.ensureSortC
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).K
        ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "ensure_sort") := by
  intro _ _
  exact ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3
    (ro := ConLecheX86.Text.Version14.rodata) _ _ _
    (ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop P.M (viewsAt P.M P.Lw P.is n).WL (knotFns_at P n))

theorem whnfTele_atM (P : MapAt) (n : Nat)
    (knotFns_at : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL)
    (whnfTele_tierM_atKV : ∀ (code ro : Program) (M : LMap) (V : Views),
      ∀ [XHost] [HostOf code ro] (_P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
        {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.ib_whnf_tele k →
        ∀ c nd : Nat, 48 + c ≤ nd →
        (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot
          knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
        (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) c).Meets 0
          (Kraken.Labels.label! "st_mk_fvar") →
        (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) c).Meets 0
          (Kraken.Labels.label! "inst1_m") →
        (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_whnf_tele"))
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : TierI) (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
      (_h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry) (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (nw : Nat), 80 ≤ nw →
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK
        (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) nw).Meets 0
        (Kraken.Labels.label! "ib_whnf_tele") := by
  intro _ _ nw hnw
  have F := knotFns_at P n
  obtain ⟨_, h_wt⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_whnf_tele
  obtain ⟨_, h_fv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h_bvar⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, h_proj⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, h_wrap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, h_ir⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  have hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) 32).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") :=
    leafMkFVarIK_of_mkFVarCM P.M (viewsAt P.M P.Lw P.is n).WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) rfl
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h_fv h_gf) 32
  have hcal : ∀ st0 i0, ConLecheX86.F2.Prove.Walk.CalleesM
      (ConLecheX86.F2.Compose.Bridge.freshT
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) 0 :=
    fun st0 i0 => ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk h_app h_lam h_pi h_bvar h_let h_proj h_wrap i0 st0
  have hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) 32).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
    ConLecheX86.F2.Compose.Bridge.LeafReadersB.leafInst1IK_of_inst1C _
      (ConLecheX86.F2.Compose.Bridge.L38.meets_of_withSFit
        (ConLecheX86.F2.Compose.Bridge.L38.inst1C_fitM P.is (viewsAt P.M P.Lw P.is n).WL
          (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) rfl 32)
        (ConLecheX86.F2.Compose.Bridge.L38.inst1C_of_calleesM P.M (viewsAt P.M P.Lw P.is n).WL
          (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) rfl
          (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM P.M (viewsAt P.M P.Lw P.is n).WL)
          (by omega) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega) hcal h_ir))
  exact whnfTele_tierM_atKV ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata P.M
    (viewsAt P.M P.Lw P.is n) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc h_wt 32 nw (by omega)
    (ConLecheX86.F2.Compose.KnotM.whnfMeetsM P.M (viewsAt P.M P.Lw P.is n).WL F knotFuel)
    hfv hi1

end ConLecheX86.F2.Compose.Supply.FrmAt
