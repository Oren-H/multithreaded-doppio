import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.F4
import ConLecheX86.F2.Compose.Closed.leqv_get
import ConLecheX86.F2.Compose.Closed.leqv_put
import ConLecheX86.F2.Compose.Closed.st_mk_lsucc
import ConLecheX86.F2.Compose.Closed.st_mk_lmax
import ConLecheX86.F2.Compose.Closed.st_mk_limax
import ConLecheX86.F2.Compose.Closed.st_mk_lzero
import ConLecheX86.F2.Compose.Closed.BrdM
import ConLecheX86.F2.Compose.Closed.BrdRrM
import ConLecheX86.F2.Compose.Closed.PartAnnIdentM
import ConLecheX86.F2.Compose.Closed.PartsAtM
import ConLecheX86.F2.Compose.Closed.PartsOfM
import ConLecheX86.F2.Compose.Closed.LiftLooseM
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Prove.F5.InstLiftKWholeM
import ConLecheX86.F2.Prove.Lvl.EqvList
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Lvl.EqvListText
import ConLecheX86.F2.Compose.Bridge.SFitWholeMText
import ConLecheX86.F2.Compose.Supply.WalkCallees
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.BrdTopM

variable [XHost]

def HAnnIdent : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (W : ConLecheX86.F2.Prove.F7.KView),
    T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W → ∀ {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_ann_ident k → ∀ (nd n : Nat),
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
    (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
    (ConLecheX86.F2.Prove.F11.internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str") →
    (ConLecheX86.F2.Prove.F11.mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
    (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ T.V T.I (32 + nd) n).Meets 0
      (Kraken.Labels.label! "ib_ann_ident")

def HBlockReads (ro : Program) : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
    (ConLecheX86.F2.Prove.F11.Dread.inst1C T 32).Meets 0 (Kraken.Labels.label! "inst1_m") →
    ∀ (Lk : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 144 ≤ nd →
    ConLecheX86.F2.Prove.F11.Iota.OvlRead T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) →
    (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC T Lk 304).Meets 0 (Kraken.Labels.label! "ib_rule_reads") →
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC T (ConLecheX86.F2.Prove.F11.Iota.crecV T Lk) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads")

def HPartsOf : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_of k → ∀ (nd : Nat), nd + 64 ≤ ConLecheX86.Prove.F7.cStackSlack →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ ConLecheX86.Model.RState T.I).Meets 0
      (Kraken.Labels.label! "ib_strip_pis") →
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose") →
    (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") →
    (ConLecheX86.F2.Prove.F11.spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len") →
    ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.dropVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars") →
    (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of")

def HPiTele : Prop :=
  ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k →
    (ConLecheX86.F2.Prove.F11.Iota.piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")

def HLiftLoose : Prop :=
  ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
    (∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → k.walk.length = ConLecheX86.Prove.Walk.aWords) →
    (∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → ConLecheX86.Prove.Walk.StampsLe k.gen k.walk) →
    (∀ {fe img} {k : ConLecheX86.F2.Prove.View.KeptW} {σ} {gen' : BitVec 32} {ws' : List (BitVec 64)},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → ws'.length = ConLecheX86.Prove.Walk.aWords →
      ConLecheX86.Prove.Walk.StampsLe gen' ws' →
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img
        (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k gen' ws') σ) →
    ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {mk nd : Nat},
    16 ≤ nd → 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack →
    (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
    (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
    ∀ {k : Nat}, XInfixAt ConLecheX86.F2.Prove.Walk.LiftCode.code k →
    (∀ vi0, ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) mk) →
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose")

structure RrCallees : Prop where
  hAe : ConLecheX86.F2.Compose.Closed.BrdRrM.HAe
  parts_at : ConLecheX86.F2.Compose.Closed.PartsAtM.Callees
  parts_at_closed : ConLecheX86.F2.Compose.Closed.PartsAtM.ClosedCallees
  w108 : ConLecheX86.F2.Compose.Closed.PartC3.Callees
  ann_ident : HAnnIdent

variable [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]

/-! ## The theorems -/

theorem lvl_native_c3 (vi0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
  have P_fix := ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, h_eqv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
  obtain ⟨_, h_simp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_simplify
  obtain ⟨_, h_leq⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_leq
  obtain ⟨_, h_subst⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  obtain ⟨_, h_succ⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, h_max⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, h_imax⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, h_zero⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, h_get⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_leqv_get
  obtain ⟨_, h_put⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_leqv_put
  have hsubst := ConLecheX86.F2.Compose.F4.lvl_subst_whole_of_placements
    (code := ConLecheX86.Text.Version26.code) (ro := ConLecheX86.Text.Version26.rodata)
    (fun hk => ConLecheX86.F2.Compose.Closed.st_mk_lsucc_closed (ro := ConLecheX86.Text.Version26.rodata) P_fix hk)
    (fun hk => ConLecheX86.F2.Compose.Closed.st_mk_lmax_closed (ro := ConLecheX86.Text.Version26.rodata) P_fix hk)
    (fun hk => ConLecheX86.F2.Compose.Closed.st_mk_limax_closed (ro := ConLecheX86.Text.Version26.rodata) P_fix hk)
    h_subst h_succ h_max h_imax
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_lsucc_closed (ro := ConLecheX86.Text.Version26.rodata) P_fix h_succ) (d := 0)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_lmax_closed (ro := ConLecheX86.Text.Version26.rodata) P_fix h_max) (d := 0)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_limax_closed (ro := ConLecheX86.Text.Version26.rodata) P_fix h_imax) (d := 0)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native G
    (ConLecheX86.F2.Compose.Closed.st_mk_lzero_closed (ro := ConLecheX86.Text.Version26.rodata) P_fix h_zero) (d := 0)
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    ConLecheX86.F2.Compose.Bridge.lkeep_wTg ConLecheX86.F2.Prove.View.lkeep_storeT vi0
  have hsimp := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets h_simp hsucc hmax himax hkeep
  have hcore :=
    ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq h_leq hsimp (hsubst vi0) hzero hsucc hmax himax
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq h_leq h_eqv
    (ConLecheX86.F2.Compose.Closed.leqv_get_closed h_get) (ConLecheX86.F2.Compose.Closed.leqv_put_closed h_put)
    hsimp hcore

theorem flk_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv k →
      ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv") :=
  fun _ m => ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M V.WL lvl_native_c3 m

theorem flkl_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
      ∀ m : Nat, (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") :=
  fun hk m => ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_list_meetsK_closedM M V.WL
    (fun vi0 => ConLecheX86.F2.Prove.Lvl.EqvList.lvl_equiv_list_meets hk (lvl_native_c3 vi0)) m

theorem hai_c3M (hAI : HAnnIdent) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (Mr : Nat) :
    (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (32 + Mr) ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "ib_ann_ident") := by
  obtain ⟨_, h_ai⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_ann_ident
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h_is⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_intern_str
  obtain ⟨_, h_ns⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nstr
  obtain ⟨_, h_ef⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, h_gv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Compose.Closed.PartAnnIdentM.ib_ann_ident_closed_tierM hAI
    (fun hk' => ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk')
    (fun hk' => ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 hk' h_gv)
    (fun hk' => ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets_full hk' h_gf)
    M V Mr ConLecheX86.Prove.F7.fuelTop h_ai h_bv h_is h_ns h_ef

theorem ib_rule_reads_c3M_top (R : RrCallees)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (IV : ConLecheX86.F2.Prove.F5.InstLiftK.ILView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (Mr : Nat)
    (hM : 32 ≤ Mr) (hMs : Mr + 176 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpo : (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (112 + Mr)).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_of")) :
    (ConLecheX86.F2.Prove.F11.Iota.ruleReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (272 + Mr)).Meets 0
      (Kraken.Labels.label! "ib_rule_reads") :=
  ConLecheX86.F2.Compose.Closed.BrdRrM.ib_rule_reads_c3M R.hAe M V
    (ro := ConLecheX86.Text.Version26.rodata)
    (flk_c3M M V) (flkl_c3M M V) L Mr (hai_c3M R.ann_ident M V Mr) hpo
    (ConLecheX86.F2.Compose.Closed.PartsAtM.ib_iota_parts_at_closed_c3rM R.parts_at R.parts_at_closed R.w108
      M V IV L Mr hM (by omega))

theorem ib_block_reads_c3M_top (R : RrCallees) (hBR : HBlockReads ConLecheX86.Text.Version26.rodata)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (IV : ConLecheX86.F2.Prove.F5.InstLiftK.ILView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (nd : Nat) (hnd : 144 ≤ nd)
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hpo : (ConLecheX86.F2.Prove.F11.Iota.iotaPartsOfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (112 + 32)).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_of")) :
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads") :=
  ConLecheX86.F2.Compose.Closed.BrdM.ib_block_reads_c3M (ro := ConLecheX86.Text.Version26.rodata) hBR M V L nd hnd hi1
    (ib_rule_reads_c3M_top R M V IV L 32 (Nat.le_refl 32)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega) hpo)

theorem ib_block_reads_c3M_topP (R : RrCallees) (hBR : HBlockReads ConLecheX86.Text.Version26.rodata)
    (hPO : HPartsOf) (hPT : HPiTele)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (nd : Nat) (hnd : 144 ≤ nd)
    (hll : ∀ nd : Nat, 16 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "lift_loose"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads") :=
  ib_block_reads_c3M_top R hBR M V (ConLecheX86.F2.Prove.F5.InstLiftK.ilViewWholeM M V.WL) L nd hnd hi1
    (ConLecheX86.F2.Compose.Closed.PartsOfM.ib_iota_parts_of_tierM (ro := ConLecheX86.Text.Version26.rodata)
      hPO hPT M V hll hi1 32 (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega))

theorem ib_block_reads_c3M_topF (R : RrCallees) (hBR : HBlockReads ConLecheX86.Text.Version26.rodata)
    (hPO : HPartsOf) (hPT : HPiTele) (hLL : HLiftLoose)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (nd : Nat) (hnd : 144 ≤ nd)
    (hi1 : (ConLecheX86.F2.Prove.F11.Dread.inst1C (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads") :=
  ib_block_reads_c3M_topP R hBR hPO hPT M V L nd hnd
    (ConLecheX86.F2.Compose.Closed.LiftLooseM.lift_loose_c3M (ro := ConLecheX86.Text.Version26.rodata) hLL M V _
      (ConLecheX86.F2.Compose.Closed.BrdM.tierOfM_V_whole M V)) hi1

theorem inst1_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) {ℓ : Nat}
    (hMap : M.Is ℓ) :
    (ConLecheX86.F2.Prove.F11.Dread.inst1C (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m") := by
  obtain ⟨_, hkir⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, hkap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkla⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkpi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkbv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkle⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkpr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkwr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.L38.inst1C_plainM_of_callees hMap V.WL _
    (ConLecheX86.F2.Compose.Closed.BrdM.tierOfM_V_whole M V)
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) (Nat.le_refl 32)
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (fun st0 i0 => ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk hkap hkla hkpi hkbv hkle
      hkpr hkwr i0 st0)
    hkir

/-- **The field `AllF11bIota.ib_block_reads`' conclusion at the map's tier, every callee supplied**, at room
`240 + nd`, `144 ≤ nd`. Premises over the map: its layout law `hMap`; and the named hypotheses `R`, `hBR`, `hPO`,
`hPT`, `hLL`. -/
theorem ib_block_reads_c3M_closed (R : RrCallees) (hBR : HBlockReads ConLecheX86.Text.Version26.rodata)
    (hPO : HPartsOf) (hPT : HPiTele) (hLL : HLiftLoose)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) {ℓ : Nat} (hMap : M.Is ℓ)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (nd : Nat) (hnd : 144 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Iota.blockReadsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L) (240 + nd)).Meets 0
      (Kraken.Labels.label! "ib_block_reads") :=
  ib_block_reads_c3M_topF R hBR hPO hPT hLL M V L nd hnd (inst1_c3M M V hMap)

end ConLecheX86.F2.Compose.Closed.BrdTopM
