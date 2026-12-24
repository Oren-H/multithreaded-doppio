import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.ClassReadM
import ConLecheX86.F2.Prove.F11.DreadReadProof
import ConLecheX86.F2.Prove.F11.DreadMinor
import ConLecheX86.F2.Prove.F11.G0.OpenPisText
import ConLecheX86.F2.Prove.F11.DreadSlotsProof
import ConLecheX86.F2.Compose.Closed.st_mk_proj
import ConLecheX86.F2.Compose.Closed.st_mk_let
import ConLecheX86.F2.Compose.Closed.st_mk_bvar
import ConLecheX86.F2.Compose.Closed.st_mk_app
import ConLecheX86.F2.Compose.Closed.st_mk_fvar
import ConLecheX86.F2.Compose.Closed.ib_class_of_motive_var
import ConLecheX86.F2.Compose.Closed.spine_len
import ConLecheX86.F2.Compose.Closed.ib_class_read_minor
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Closed.st_mk_lam
import ConLecheX86.F2.Compose.Bridge.SFitWholeMText
import ConLecheX86.F2.Compose.Supply.PartWalkText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Closed.env_find
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part1

open Kraken.X64

set_option autoImplicit false
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.F11Edges.Part88c.PartRM

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
variable [XHost]

/-- **CALL EDGE `ib_class_read_slots → inst1_m`**, over the map: the substitution that keeps a memo of the walked
nodes. NOT FROM THE CALLER: `L`, `hV` and `32 ≤ ni`. -/
theorem edge_ib_class_read_slots__inst1M [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (ni : Nat) (hni : 32 ≤ ni)
    {k_ir k_app k_lam k_pi k_bvar k_let k_proj k_wrap : Nat}
    (p_inst_rev_m : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_ir)
    (p_st_mk_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (p_st_mk_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (p_st_mk_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (p_st_mk_bvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bvar)
    (p_st_mk_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (p_st_mk_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap) :
    (ConLecheX86.F2.Prove.F11.Dread.inst1C T ni).Meets 0 (Kraken.Labels.label! "inst1_m") :=
  ConLecheX86.F2.Compose.Bridge.L38.inst1C_plainM_of_callees (dm := 16) hM L T hV
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) hni
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
    (fun st0 i0 => ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk p_st_mk_app p_st_mk_lam p_st_mk_pi p_st_mk_bvar
      p_st_mk_let p_st_mk_proj p_walk_wrap i0 st0)
    p_inst_rev_m

end ConLecheX86.F2.Compose.F11Edges.Part88c.PartRM

namespace ConLecheX86.F2.Compose.Closed.Part279.PartRM

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT WkE)
variable [XHost]

/-- **`ib_open_pis` with `inst_list` discharged, at `WkE`, over the map**. -/
theorem ib_open_pis_closed_ofM
    (T : ConLecheX86.F2.Prove.F11.TierI) (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (fe : EnvV) (σ0 : RState) (x0 : ConLecheX86.F2.Prove.F7.KImg T.V) (φ0 : Nat) (lim : BitVec 64)
    {nw dm : Nat} (hnw : 32 ≤ nw) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us)
    (hm : ∀ (st0 : Store) (i0 : ConLecheX86.Prove.Store.StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (freshT (dwT (wTg i0)) st0) g) dm dd).Meets dd
        (Kraken.Labels.label! "inst_list"))
    (hfv : (@ConLecheX86.F2.Prove.F11.G0.mkFVarWC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k) :
    (@ConLecheX86.F2.Prove.F11.G0.openPisC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets 0
      (Kraken.Labels.label! "ib_open_pis") := by
  letI : IndCtx RState := T.I
  letI : ConLecheX86.Link.Ind.IndLaw RState := ConLecheX86.F2.Compose.Bridge.dvLaw T
  exact ConLecheX86.F2.Prove.F11.G0.OpenPis.ib_open_pis_meets (WkE T fe σ0 x0 φ0 lim nw) hk
    (ConLecheX86.F2.Compose.F11Edges.Part279.PartRM.edge_ib_open_pis__inst_listM T M L hV fe σ0 x0 φ0 lim hnw hdm hD
      hm)
    hfv

end ConLecheX86.F2.Compose.Closed.Part279.PartRM

namespace ConLecheX86.F2.Compose.Closed.PartRead.PartRM

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.Closed

def OpenPisWholeM : Prop :=
  ∀ [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK],
    ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code → ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code →
    ConLecheX86.Text.Version37.fn.st_mk_app <:+: code → ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code →
    ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code → ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code →
    ConLecheX86.Text.Version37.fn.st_mk_let <:+: code → ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code →
    ConLecheX86.Text.F2.fn.walk_wrap <:+: code → ConLecheX86.Text.F2.fn.ib_open_pis <:+: code →
    ConLecheX86.Text.F2.fn.inst_list <:+: code → ConLecheX86.Text.Version37.fn.inst_rev_m <:+: code →
    ∀ (M : LMap) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW → ConLecheX86.F2.Compose.Bridge.TGen T.V →
      (ConLecheX86.F2.Prove.F11.Dread.openPisC T 80).Meets 0 (Kraken.Labels.label! "ib_open_pis")

def MinorMeets : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) [XHost] {k : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.ib_class_read_minor k → ∀ {no nd : Nat}, no + 96 ≤ nd →
    (ConLecheX86.F2.Prove.F11.Dread.openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis") →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.Dread.minorC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read_minor")

def ReadMeets : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) [XHost] {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_class_read k → ∀ {no ns nd : Nat}, no + 112 ≤ nd → ns + 112 ≤ nd →
    (ConLecheX86.F2.Prove.F11.Dread.openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis") →
    (ConLecheX86.F2.Prove.F11.Dread.slotsC T ns).Meets 0 (Kraken.Labels.label! "ib_class_read_slots") →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    ConLecheX86.Prove.F11.ClassOfMotiveVar.comvC.Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var") →
    (ConLecheX86.F2.Prove.F11.Dread.readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read")

theorem open_pis_wholeM : OpenPisWholeM := by
  intro _ code ro _ _ _ P_st_mk_fvar P_st_gen_fix P_st_mk_app P_st_mk_lam P_st_mk_pi P_st_mk_bvar P_st_mk_let
    P_st_mk_proj P_walk_wrap P_ib_open_pis P_inst_list P_inst_rev_m M L2 LW T hV G
  obtain ⟨_, h_mf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_fvar
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_app
  obtain ⟨_, h_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lam
  obtain ⟨_, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_pi
  obtain ⟨_, h_bv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_bvar
  obtain ⟨_, h_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_let
  obtain ⟨_, h_pj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_proj
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  obtain ⟨_, h_op⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_open_pis
  obtain ⟨_, h_il⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_inst_list
  obtain ⟨_, h_irm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_inst_rev_m
  have calM : ∀ (st0 : Store) (i0 : ConLecheX86.Prove.Store.StoreTImg),
      ConLecheX86.F2.Prove.Walk.CalleesM
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))
          st0) 16 := fun st0 i0 =>
    have cal := ConLecheX86.F2.Compose.Bridge.walkCallees_wk i0 st0 (st_mk_app_closed h_app) (st_mk_lam_closed h_lam)
      (st_mk_pi_closed h_pi) (st_mk_bvar_closed h_bv) (st_mk_let_closed h_let) (st_mk_proj_closed h_pj)
      (walk_wrap_closed h_ww) (dm := 16) (by decide)
    { app := cal.app
      appSwk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 h_app
      appNew := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 h_app
      lam := cal.lam, pi := cal.pi, keep := cal.keep, bvar := cal.bvar, letE := cal.letE, proj := cal.proj,
      wrap := cal.wrap, zero := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.out, wk := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.keep, deep := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.deep, spine := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.spine, was := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.was, back := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.back,
      decl := cal.decl, dm_lt := cal.dm_lt, dm_ge := Nat.le_refl _ }
  exact ConLecheX86.F2.Compose.Bridge.openPisDC_of_openPisC T (nw := 32) (by lia) (fun fe σ0 x0 φ0 lim =>
    ConLecheX86.F2.Compose.Closed.Part279.PartRM.ib_open_pis_closed_ofM T M LW hV fe σ0 x0 φ0 lim (nw := 32) (dm := 16)
      (by lia) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M LW)
      (fun st0 i0 g dd => ConLecheX86.F2.Prove.F5.InstList.inst_list_meets_text h_il h_irm (calM st0 i0)
        (ConLecheX86.F2.Compose.Supply.StepWalk.walks_of_text h_irm (calM st0 i0)) g dd)
      (ConLecheX86.F2.Compose.Bridge.mkFVarWC_of_mkFVarC_E T G fe σ0 x0 φ0 lim 32
        (st_mk_fvar_closed (code := code) (ro := ro) P_st_gen_fix h_mf))
      h_op)

theorem minor_meets_holds : MinorMeets := by
  intro T _ k hk no nd hnd hop hal
  exact ConLecheX86.F2.Prove.F11.Dread.MinorP.minor_meets T hk hnd hop hal

theorem read_meets_holds : ReadMeets := by
  intro T _ k hk no ns nd hno hns hop hsl hal hcv
  exact ConLecheX86.F2.Prove.F11.Dread.ReadProof.ib_class_read_meets T hk hno hns hop hsl hal hcv

theorem ib_class_read_slots_ofM [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (h_open_pis : OpenPisWholeM) (minor_meets : MinorMeets)
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code)
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_env_find : ConLecheX86.Text.F2.fn.env_find <:+: code)
    (P_st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
    (P_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (P_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (P_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (P_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
    (P_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (P_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (P_ib_class_read_minor : ConLecheX86.Text.Version37.fn.ib_class_read_minor <:+: code)
    (P_ib_open_pis : ConLecheX86.Text.F2.fn.ib_open_pis <:+: code)
    (P_inst_list : ConLecheX86.Text.F2.fn.inst_list <:+: code)
    (P_inst_rev_m : ConLecheX86.Text.Version37.fn.inst_rev_m <:+: code)
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW) (G : ConLecheX86.F2.Compose.Bridge.TGen T.V)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_class_read_slots k)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nm ni nf nd : Nat}
    (hnm : nm + 144 ≤ nd) (hni : ni + 144 ≤ nd) (hnf : nf + 144 ≤ nd) (hni32 : 32 ≤ ni) (hnm176 : 176 ≤ nm) :
    (ConLecheX86.F2.Prove.F11.Dread.slotsC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read_slots") := by
  obtain ⟨_, h_sp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_spine
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  obtain ⟨_, h_ef⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_env_find
  obtain ⟨_, h_mf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_fvar
  obtain ⟨_, h_irm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_inst_rev_m
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_app
  obtain ⟨_, h_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lam
  obtain ⟨_, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_pi
  obtain ⟨_, h_bv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_bvar
  obtain ⟨_, h_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_let
  obtain ⟨_, h_pj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_proj
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  obtain ⟨_, h_mi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_class_read_minor
  have hop := h_open_pis (code := code) (ro := ro) P_st_mk_fvar P_st_gen_fix P_st_mk_app P_st_mk_lam
    P_st_mk_pi P_st_mk_bvar P_st_mk_let P_st_mk_proj P_walk_wrap P_ib_open_pis P_inst_list P_inst_rev_m M LW T hV G
  have hmi : (ConLecheX86.F2.Prove.F11.Dread.minorC T nm).Meets 0 (Kraken.Labels.label! "ib_class_read_minor") :=
    ib_class_read_minor_closed (code := code) (ro := ro) minor_meets P_ib_alloc T h_mi (no := 80) (nd := nm)
      (by lia) hop
  exact ConLecheX86.F2.Prove.F11.Dread.SlotsProof.ib_class_read_slots_meets T hk L hnm hni hnf hmi
    (spine_len_closed h_sp) (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 h_sp) (env_find_closed h_ef)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.leafMkFVarIK_of_mkFVarCM M LW T hV
      (st_mk_fvar_closed (code := code) (ro := ro) P_st_gen_fix h_mf) nf)
    (ConLecheX86.F2.Compose.F11Edges.Part88c.PartRM.edge_ib_class_read_slots__inst1M
      M hM LW T hV ni hni32 h_irm h_app h_lam h_pi h_bv h_let h_pj h_ww)
    (ib_alloc_closed h_al)

theorem ib_class_read_ofM [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (h_open_pis : OpenPisWholeM) (minor_meets : MinorMeets) (read_meets : ReadMeets)
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code)
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_env_find : ConLecheX86.Text.F2.fn.env_find <:+: code)
    (P_st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
    (P_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (P_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (P_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (P_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
    (P_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (P_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (P_ib_class_read_minor : ConLecheX86.Text.Version37.fn.ib_class_read_minor <:+: code)
    (P_ib_open_pis : ConLecheX86.Text.F2.fn.ib_open_pis <:+: code)
    (P_inst_list : ConLecheX86.Text.F2.fn.inst_list <:+: code)
    (P_inst_rev_m : ConLecheX86.Text.Version37.fn.inst_rev_m <:+: code)
    (P_ib_class_read_slots : ConLecheX86.Text.Version37.fn.ib_class_read_slots <:+: code)
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW) (G : ConLecheX86.F2.Compose.Bridge.TGen T.V)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_read k)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {ns nm ni nf nd : Nat}
    (hns : ns + 112 ≤ nd) (hno : 192 ≤ nd)
    (hnm : nm + 144 ≤ ns) (hni : ni + 144 ≤ ns) (hnf : nf + 144 ≤ ns) (hni32 : 32 ≤ ni) (hnm176 : 176 ≤ nm) :
    (ConLecheX86.F2.Prove.F11.Dread.readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read") := by
  obtain ⟨_, h_sl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_class_read_slots
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  obtain ⟨_, h_mi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_class_read_minor
  exact read_meets T hk (no := 80) (by lia) hns
    (h_open_pis (code := code) (ro := ro) P_st_mk_fvar P_st_gen_fix P_st_mk_app P_st_mk_lam P_st_mk_pi
      P_st_mk_bvar P_st_mk_let P_st_mk_proj P_walk_wrap P_ib_open_pis P_inst_list P_inst_rev_m M LW T hV G)
    (ib_class_read_slots_ofM (code := code) (ro := ro) (@h_open_pis) minor_meets P_spine P_ib_alloc P_env_find
      P_st_mk_fvar P_st_gen_fix P_st_mk_app P_st_mk_lam P_st_mk_pi P_st_mk_bvar P_st_mk_let
      P_st_mk_proj P_walk_wrap P_ib_class_read_minor P_ib_open_pis P_inst_list P_inst_rev_m M hM LW T hV G h_sl L
      hnm hni hnf hni32 hnm176)
    (ib_alloc_closed h_al)
    (ib_class_of_motive_var_closed h_mi)

theorem p16_spine : ConLecheX86.Text.F2.fn.spine <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_spine

theorem p16_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc

theorem p16_env_find : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_env_find

theorem p16_st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar

theorem p16_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix

theorem p16_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app

theorem p16_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam

theorem p16_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi

theorem p16_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar

theorem p16_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let

theorem p16_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj

theorem p16_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap

theorem p16_ib_class_read_minor : ConLecheX86.Text.Version37.fn.ib_class_read_minor <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_ib_class_read_minor

theorem p16_ib_open_pis : ConLecheX86.Text.F2.fn.ib_open_pis <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_ib_open_pis

theorem p16_inst_list : ConLecheX86.Text.F2.fn.inst_list <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_inst_list

theorem p16_inst_rev_m : ConLecheX86.Text.Version37.fn.inst_rev_m <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m

theorem p16_ib_class_read_slots : ConLecheX86.Text.Version37.fn.ib_class_read_slots <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_ib_class_read_slots

theorem p16_ib_class_read : ConLecheX86.Text.F2.fn.ib_class_read <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_ib_class_read

theorem ib_class_read_closed_c16 {ro : Program}
    (h_open_pis : OpenPisWholeM) (minor_meets : MinorMeets) (read_meets : ReadMeets) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
      (M : LMap) {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2}
      (LW : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW → ConLecheX86.F2.Compose.Bridge.TGen T.V →
      ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V →
      ∀ {ns nm ni nf nd : Nat}, ns + 112 ≤ nd → 192 ≤ nd →
      nm + 144 ≤ ns → ni + 144 ≤ ns → nf + 144 ≤ ns → 32 ≤ ni → 176 ≤ nm →
      (ConLecheX86.F2.Prove.F11.Dread.readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read") := by
  intro _ _ M Lb hM L2 LW T hV G L ns nm ni nf nd hns hno hnm hni hnf hni32 hnm176
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) p16_ib_class_read
  exact ib_class_read_ofM (code := ConLecheX86.Text.Version37.code) (ro := ro) (@h_open_pis) minor_meets read_meets
    p16_spine p16_ib_alloc p16_env_find p16_st_mk_fvar p16_st_gen_fix p16_st_mk_app p16_st_mk_lam
    p16_st_mk_pi p16_st_mk_bvar p16_st_mk_let p16_st_mk_proj p16_walk_wrap p16_ib_class_read_minor p16_ib_open_pis
    p16_inst_list p16_inst_rev_m p16_ib_class_read_slots M hM LW T hV G hk L hns hno hnm hni hnf hni32 hnm176

theorem ib_class_read_tierM_of {ro : Program} {V : ConLecheX86.F2.Compose.Views}
    (h_open_pis : OpenPisWholeM) (minor_meets : MinorMeets) (read_meets : ReadMeets) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
      (M : LMap) {Lb : Nat}, M.Is Lb →
      ConLecheX86.F2.Compose.Bridge.TGen (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) →
      ∀ {nd : Nat}, 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_class_read") := by
  intro _ _ M Lb hM G nd hnd
  exact ib_class_read_closed_c16 (ro := ro) (@h_open_pis) minor_meets read_meets M hM V.WL
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) G
    (ConLecheX86.F2.Compose.Bridge.EnvLinkW.envLinkWithEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    (ns := 320) (nm := 176) (ni := 160) (nf := 160)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

theorem ib_class_read_tierM_of_closed {ro : Program} {V : ConLecheX86.F2.Compose.Views} :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
      (M : LMap) {Lb : Nat}, M.Is Lb →
      ConLecheX86.F2.Compose.Bridge.TGen (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) →
      ∀ {nd : Nat}, 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_class_read") :=
  ib_class_read_tierM_of (ro := ro) (V := V) (@open_pis_wholeM) minor_meets_holds read_meets_holds

end ConLecheX86.F2.Compose.Closed.PartRead.PartRM
