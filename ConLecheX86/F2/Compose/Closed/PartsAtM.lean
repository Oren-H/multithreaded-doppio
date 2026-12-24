import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Bridge.LiftX
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F5.InstLiftK
import ConLecheX86.F2.Prove.F5.InstLiftKDw
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.LiftIlpXPlain
import ConLecheX86.F2.Prove.F5c.IlpXM
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.AllocKW
import ConLecheX86.F2.Compose.Bridge.StripPisKW
import ConLecheX86.F2.Compose.Bridge.MakerLeafM
import ConLecheX86.F2.Compose.Bridge.PartB21M
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.Values.F2C3Chunk
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Model.Store
open ConLecheX86.Prove.Store (Tables2 StoreTImg DeclWordOK2)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.PartsAtM

structure LiftXCallees : Prop where
  instLiftXK_meets_of : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {entry : Int64},
    (ConLecheX86.F2.Prove.F11.Tbl.instLiftK T nd).Meets 0 entry →
    (ConLecheX86.Compose.Bridge.LiftX.withArgs (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd)
      (fun a => ¬ (a.a.loc = ConLecheX86.F2.Prove.F11.Iota.PA.ULoc.own))).Meets 0 entry →
    (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd).Meets 0 entry
  instLiftXK_env_of_native_dw : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (IV : ConLecheX86.F2.Prove.F5.InstLiftK.ILView T.V)
    {nd mk : Nat} {entry : Int64},
    (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg T.V) σ, ConLecheX86.F2.Prove.F7.KRep T.V fe x σ →
      DeclWordOK2 σ.store x.img.us) →
    80 ≤ nd → 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack →
    (∀ (st0 : ConLecheX86.Model.Store) (tv0 : T.V.T.Img) (dd : Nat),
      (ConLecheX86.F2.Prove.F5.InstLift.instLiftC (ConLecheX86.F2.Prove.F5.InstLiftK.ilTd T.V st0 tv0) mk dd).Meets
        (dd + 16) entry) →
    (ConLecheX86.Compose.Bridge.LiftX.withArgs (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd)
      (fun a => ¬ (a.a.loc = ConLecheX86.F2.Prove.F11.Iota.PA.ULoc.own))).Meets 0 entry

structure Callees : Prop extends LiftXCallees where
  ib_iota_parts_at_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_at k →
    ∀ (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat),
    n1 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack → n2 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack →
    n3 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack → n4 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack →
    n6 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack → n7 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack →
    n8 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack →
    (ConLecheX86.F2.Prove.F11.Iota.PA.allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.Iota.PA.mkLListXK T L n1).Meets 0 (Kraken.Labels.label! "st_mk_llist") →
    (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T n2).Meets 0 (Kraken.Labels.label! "st_mk_lparam") →
    (ConLecheX86.F2.Prove.F11.mkBVarK T n3).Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n4).Meets 0 (Kraken.Labels.label! "inst_lparams") →
    (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T n5).Meets 0 (Kraken.Labels.label! "ib_strip_pis") →
    (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L n6).Meets 0 (Kraken.Labels.label! "inst_lift") →
    (ConLecheX86.F2.Prove.F11.spineLenK T n7).Meets 0 (Kraken.Labels.label! "spine_len") →
    (ConLecheX86.F2.Prove.F11.G2.spineFillG T n8).Meets 0 (Kraken.Labels.label! "spine_fill") →
    (ConLecheX86.F2.Prove.F11.Iota.iotaPartsAtL T L
        (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8))))))))).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_at")
  mkLListXK_of_mkLListCM : ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (LW : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW →
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {entry : Int64},
    ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 entry → ∀ (nd : Nat),
    (ConLecheX86.F2.Prove.F11.Iota.PA.mkLListXK T L nd).Meets 0 entry

structure ClosedCallees : Prop where
  allF5_of_c3 : ∀ (ro : Program) (V : ConLecheX86.F2.Compose.Views),
    ConLecheX86.F2.Compose.AllF5 ConLecheX86.Text.Version37.code ro V
  inst_lift_tab : ∀ [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {T : Tables2} {dm k kl : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k →
    XInfixAt ConLecheX86.Text.Version37.fn.lift_loose kl → ConLecheX86.F2.Prove.Walk.Callees T dm → 32 ≤ dm → ∀ dd,
    (ConLecheX86.F2.Prove.F5.InstLift.instLiftC T dm dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift")
  walkCallees_c3 : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (i0 : StoreTImg) (st0 : ConLecheX86.Model.Store) {dm : Nat}, dm < 2 ^ 32 →
    ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.freshT
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) dm

variable [XHost]

theorem ilpXK_of_fieldM (f_inst_lparams : ∀ {T : Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k →
      ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    {k_ilp dm : Nat} (p_inst_lparams : XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k_ilp)
    (cal : ∀ i0, ConLecheX86.F2.Prove.F5c.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) dm)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {n : Nat} (hn : 32 ≤ n) :
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  ConLecheX86.F2.Prove.F5c.Lift.IlpX.instLPXK_of_lpsFit
    (ConLecheX86.F2.Prove.F5c.Lift.IlpXM.instLPXK_of_native_dw M Lw T hV L hn
      (fun i0 => f_inst_lparams p_inst_lparams (cal i0)))

theorem instLiftXK_whole_of_nativeM (HX : LiftXCallees)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (IV : ConLecheX86.F2.Prove.F5.InstLiftK.ILView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW))
    {nd mk : Nat} {entry : Int64} (hnd : 80 ≤ nd)
    (hmk : 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack)
    (h : ∀ (st0 : ConLecheX86.Model.Store) (tv0 : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).T.Img) (dd : Nat),
      (ConLecheX86.F2.Prove.F5.InstLift.instLiftC
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT
          (ConLecheX86.F2.Prove.F5.InstLiftK.geomT (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW) tv0)) st0)
        mk dd).Meets (dd + 16) entry) :
    (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine HX.instLiftXK_meets_of _ L nd
    (ConLecheX86.F2.Prove.F5.InstLiftK.instLiftKZ_of_native_dw _ IV
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M LW) hnd hmk h) ?_
  exact HX.instLiftXK_env_of_native_dw _ L IV
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M LW) hnd hmk h

theorem ib_iota_parts_at_c3M (H : Callees) {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {V : ConLecheX86.F2.Compose.Views}
    [HostOf ConLecheX86.Text.Version37.code ro]
    (f_ib_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (f_ib_strip_pis : ∀ (σ : Type) [ConLecheX86.Model.Ind.IndCtx σ] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k →
      (ConLecheX86.F2.Prove.F11.G0.stripPisC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (f_spine_len : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.spine k →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (f_spine_fill : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.spine k →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (f_inst_lparams : ∀ {T : Tables2} {dm k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees T dm →
      (ConLecheX86.F2.Prove.F5c.ilpC T).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (f_st_mk_llist : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k →
      ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (f_st_mk_lparam : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.st_mk_lparam k →
      ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (cal : ∀ i0, ConLecheX86.F2.Prove.F5c.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) 0)
    (IV : ConLecheX86.F2.Prove.F5.InstLiftK.ILView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    {mk : Nat} (hmk : 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack)
    (h_tab : ∀ (st0 : ConLecheX86.Model.Store)
      (tv0 : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL).T.Img) (dd : Nat),
      (ConLecheX86.F2.Prove.F5.InstLift.instLiftC
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT
          (ConLecheX86.F2.Prove.F5.InstLiftK.geomT (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) tv0)) st0)
          mk dd).Meets (dd + 16)
        (Kraken.Labels.label! "inst_lift"))
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat)
    (hn1 : n1 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) (hn2 : n2 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn3 : n3 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) (hn4 : n4 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn6 : n6 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) (hn7 : n7 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn8 : n8 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn4' : 32 ≤ n4) (hn6' : 80 ≤ n6) :
    (ConLecheX86.F2.Prove.F11.Iota.iotaPartsAtL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L
        (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8))))))))).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_at") := by
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V =
      ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL := rfl
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_iota_parts_at
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_sp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  obtain ⟨_, p_spine⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_ilp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_lparams
  obtain ⟨_, h_ll⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, h_lp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  exact H.ib_iota_parts_at_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L hk n0 n1 n2 n3 n4 n5 n6 n7 n8
    hn1 hn2 hn3 hn4 hn6 hn7 hn8
    (ConLecheX86.F2.Compose.Bridge.allocKW_of_ibAllocC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) n0
      (f_ib_alloc h_al))
    (H.mkLListXK_of_mkLListCM M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV L (f_st_mk_llist h_ll) n1)
    (ConLecheX86.F2.Compose.Bridge.MakerLeafM.leafMkLParamKM_of_mkLParamC M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (f_st_mk_lparam h_lp) n2)
    (ConLecheX86.F2.Compose.Bridge.B21.mkBVarK_of_mkBVarC
      (hV ▸ ConLecheX86.F2.Compose.Bridge.B21M.bvarLawsWholeM M V.WL) (nd := n3) (f_st_mk_bvar h_bv))
    (ilpXK_of_fieldM f_inst_lparams p_ilp cal M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV L hn4')
    (ConLecheX86.F2.Compose.Bridge.B64K.stripPisKW_of_stripPisC (Nat.zero_le n5)
      (@f_ib_strip_pis ConLecheX86.Model.RState (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I _ h_sp))
    (instLiftXK_whole_of_nativeM H.toLiftXCallees M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L hV IV hn6' hmk h_tab)
    (ConLecheX86.F2.Compose.Bridge.B22.spineLenK_of_spineLenC (nd := n7) (f_spine_len p_spine))
    (ConLecheX86.F2.Compose.Bridge.B24.spineFillG_of_spineFillC (nd := n8) (f_spine_fill p_spine))

variable [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]

/-- **`ib_iota_parts_at` at the map's tier, callees supplied**,
at every room `112 + Mr` with `32 ≤ Mr` and `Mr + 64 ≤ cStackSlack`. Left: `IV` and the module's
named bundles `H`, `HC`, `H108` (module doc). -/
theorem ib_iota_parts_at_closed_c3rM (H : Callees) (HC : ClosedCallees)
    (H108 : ConLecheX86.F2.Compose.Closed.PartC3.Callees)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (IV : ConLecheX86.F2.Prove.F5.InstLiftK.ILView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (Mr : Nat)
    (hM : 80 ≤ Mr) (hMs : Mr + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (ConLecheX86.F2.Prove.F11.Iota.iotaPartsAtL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (112 + Mr)).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_at") := by
  obtain ⟨_, p_il⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_lift
  obtain ⟨_, p_ll⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lift_loose
  have A5 := HC.allF5_of_c3 ConLecheX86.Text.Version37.rodata V
  have h := ib_iota_parts_at_c3M H (ro := ConLecheX86.Text.Version37.rodata) M (V := V)
    (fun hk => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hk)
    (fun σ _ {_} hk => ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_meets σ hk)
    (fun hk => A5.spine_len hk) (fun hk => A5.spine_fill hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_bvar_c3 (ro := ConLecheX86.Text.Version37.rodata) hk)
    (fun hk cal => A5.inst_lparams hk cal)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_llist_c3 (ro := ConLecheX86.Text.Version37.rodata) hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lparam_c3 (ro := ConLecheX86.Text.Version37.rodata) hk)
    (fun i0 => ConLecheX86.F2.Compose.Closed.PartC3.ilp_callees_c3 H108 (ro := ConLecheX86.Text.Version37.rodata) i0)
    IV L (mk := 32) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
    (fun st0 tv0 dd => HC.inst_lift_tab p_il p_ll
      (HC.walkCallees_c3 (ro := ConLecheX86.Text.Version37.rodata) tv0 st0 (by decide)) (Nat.le_refl 32) dd)
    Mr Mr Mr Mr Mr Mr Mr Mr Mr hMs hMs hMs hMs hMs hMs hMs (by lia) hM
  have hmax : max Mr (max Mr (max Mr (max Mr (max Mr (max Mr (max Mr (max Mr Mr))))))) = Mr := by lia
  rw [hmax] at h
  exact h

end ConLecheX86.F2.Compose.Closed.PartsAtM

/-! Axiom prints (guarded). -/
