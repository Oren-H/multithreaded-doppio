import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.PiDomsProof
import ConLecheX86.F2.Prove.F11.PiDomsProofE
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.SFitWhole
import ConLecheX86.F2.Compose.Bridge.Inst1KnotM
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.PiDomsProofEText
import ConLecheX86.F2.Compose.Supply.PartWalkText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Closed.PiDomsM

theorem inst1m_supplyM [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (f_st_mk_app : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (f_st_mk_lam : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k →
      ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (f_st_mk_pi : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
      ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (f_st_mk_let : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k →
      ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (f_st_mk_proj : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k →
      ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (f_walk_wrap : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    {M : LMap} {Lb : Nat} (hM : M.Is Lb)
    {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) {c : Nat} (hc : 32 ≤ c)
    {k_app k_bvar k_lam k_pi k_let k_proj k_wrap k_irm : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_bvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bvar)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_irm : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_irm) :
    (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") := by
  show (ConLecheX86.F2.Prove.F11.Dread.inst1C T c).Meets 0 (Kraken.Labels.label! "inst1_m")
  refine ConLecheX86.F2.Compose.Bridge.L38.meets_of_withSFit
    (ConLecheX86.F2.Compose.Bridge.L38.inst1C_fitM hM Lw T hTV c) ?_
  obtain ⟨V, K, I, hI, hcT⟩ := T
  dsimp only at hTV
  subst hTV
  exact ConLecheX86.F2.Compose.Bridge.L38.inst1I_of_nativeM M Lw I
    (ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, hI, hcT⟩)
    (ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, hI, hcT⟩)
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M Lw) (dm := 16) hc (by decide)
    (fun st0 vi0 g dd => ConLecheX86.F2.Compose.Bridge.L38.inst1NC_meets_of_inst1C
      (ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk h_irm h_app h_lam h_pi h_bvar h_let h_proj h_wrap
        vi0 st0 g dd))

theorem ib_target_pi_doms_with_closed_ec3M
    {ro : Program} (M : LMap) {Lb : Nat} (hM : M.Is Lb) : ∀ [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nd dI : Nat), 64 + dI ≤ nd → 32 ≤ dI →
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with") := by
  intro _ _ L2 L T hV nd dI hnd hdI
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_target_pi_doms_with
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_irm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h_bvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, h_proj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  have hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m") :=
    inst1m_supplyM
      (fun h => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h)
      (fun h => ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h)
      (fun h => ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h)
      (fun h => ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h)
      (fun h => ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h)
      (fun h => ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h)
      (fun h => ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 h)
      hM L T hV hdI h_app h_bvar h_lam h_pi h_let h_proj h_ww h_irm
  exact ConLecheX86.F2.Prove.F11.G4.PiDomsProofE.ib_target_pi_doms_with_meetsE hk T nd dI hnd
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al) hi

end ConLecheX86.F2.Compose.Closed.PiDomsM
