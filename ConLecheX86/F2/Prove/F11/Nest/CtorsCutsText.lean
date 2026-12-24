import ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
import ConLecheX86.F2.Prove.F11.Nest.PosFileCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsCuts

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)
variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **The table run**: the nine regions give `ncsC` restricted to `RootP root Fb`. -/
theorem meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) (hndS : nd + 112 ≤ cStackSlack)
    (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (hfd : Stmt.FieldsAt T nd root Fb)
    (Re : Stmt.r_entry T EL nd root Fb) (Rl : Stmt.r_loop T EL nd root Fb) (Rm : Stmt.r_min T EL nd c root Fb)
    (Rf : Stmt.r_fuel T EL nd c root Fb) (Ru : Stmt.r_u4 T EL nd root Fb) (Run : Stmt.r_u4n T EL nd root Fb)
    (Rr : Stmt.r_res T EL nd c root Fb) (Ro : Stmt.r_rocc T EL nd c root Fb) (Rn : Stmt.r_nf T EL nd c root Fb) :
    (restrictC (ncsC T EL nd) (RootP T root Fb)).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") := by
  obtain ⟨k2, hk2⟩ := ConLecheX86.F2.Prove.F11.Nest.PosFileCode.at_ib_nest_ctors hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal0, hdf, _⟩ := hcall
  simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  rw [restrict_outcome]
  exact (cuts2 T EL nd root Fb x R ra t).runs_label (fun
      | .entry => Re hk2 x R ra t
      | .loop i g => Rl hk2 hnn x R ra t i g
      | .min i g cv nF cs' => Rm hk2 hc hil hcr hin hes hwf x R ra t i g cv nF cs'
      | .fuel i g cv nF cs' cr f => Rf hk2 hndS hc hal hfd hct x R ra t i g cv nF cs' cr f
      | .u4 i j g cv nF cs' ks cu n2 cl kw nl => Ru hk2 hsu x R ra t i j g cv nF cs' ks cu n2 cl kw nl
      | .u4n i j g cv nF cs' ks cu n2 cl kw nl => Run hk2 x R ra t i j g cv nF cs' ks cu n2 cl kw nl
      | .res i g cv nF cs' ks cu n2 cl kw nl => Rr hk2 hc hsl hsf x R ra t i g cv nF cs' ks cu n2 cl kw nl
      | .rocc i u g cv nF cs' ks cu n2 cl kw nl ag => Ro hk2 hc hno x R ra t i u g cv nF cs' ks cu n2 cl kw nl ag
      | .nf i g cv nF cs' ks cu n2 cl kw nl na => Rn hk2 hc hnf x R ra t i g cv nF cs' ks cu n2 cl kw nl na) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal0, hargs.1, hargs.2, hacc⟩ hmem

set_option maxHeartbeats 4000000 in
theorem root_meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (hndS : nd + 112 ≤ cStackSlack) (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (Re : Stmt.r_entry T EL nd true 0) (Rl : Stmt.r_loop T EL nd true 0) (Rm : Stmt.r_min T EL nd c true 0)
    (Rf : Stmt.r_fuel T EL nd c true 0) (Ru : Stmt.r_u4 T EL nd true 0) (Run : Stmt.r_u4n T EL nd true 0)
    (Rr : Stmt.r_res T EL nd c true 0) (Ro : Stmt.r_rocc T EL nd c true 0) (Rn : Stmt.r_nf T EL nd c true 0) :
    (∀ f, (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields")) →
      (ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") := by
  intro hfd
  exact meets_restrict_mono (fun x h => ⟨h, fun h' => by cases h'⟩)
    (meets_of_regions T hk EL nd c true 0 hndS hc hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf
      (fun f _ => hfd f) Re Rl Rm Rf Ru Run Rr Ro Rn)

set_option maxHeartbeats 4000000 in
/-- **Inside a frame** at fuel at most `f`: the fields at `f` give `ncsCf T EL nd f`. -/
theorem nonroot_meets_of_regions {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c f : Nat) (hndS : nd + 112 ≤ cStackSlack) (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (Re : Stmt.r_entry T EL nd false f) (Rl : Stmt.r_loop T EL nd false f) (Rm : Stmt.r_min T EL nd c false f)
    (Rf : Stmt.r_fuel T EL nd c false f) (Ru : Stmt.r_u4 T EL nd false f) (Run : Stmt.r_u4n T EL nd false f)
    (Rr : Stmt.r_res T EL nd c false f) (Ro : Stmt.r_rocc T EL nd c false f) (Rn : Stmt.r_nf T EL nd c false f) :
    (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields") →
      (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") := by
  intro hfd
  exact meets_restrict_mono (fun x h => ⟨h.1, fun _ => h.2⟩)
    (meets_of_regions T hk EL nd c false f hndS hc hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf
      (fun g hg => hg.elim (fun h => by cases h) (fun h => by subst h; exact hfd)) Re Rl Rm Rf Ru Run Rr Ro Rn)

end ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
