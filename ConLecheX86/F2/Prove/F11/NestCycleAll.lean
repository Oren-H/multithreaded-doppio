import ConLecheX86.F2.Prove.F11.NestCycleN
import ConLecheX86.F2.Prove.F11.Nest.FieldsStated
import ConLecheX86.F2.Prove.F11.Nest.CtorsMeets
import ConLecheX86.F2.Prove.F11.Nest.ContKeyMeets
import ConLecheX86.F2.Prove.F11.Nest.PosStated
import ConLecheX86.F2.Prove.F11.Nest.ContNew
import ConLecheX86.F2.Prove.F11.Nest.FrameMeets
import ConLecheX86.F2.Prove.F11.Nest.Cont
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestCycleAll
import ConLecheX86.F2.Prove.F11.Nest.ContText
import ConLecheX86.F2.Prove.F11.Nest.ContKeyMeetsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.CycleAll
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)
open ConLecheX86.Prove.F11.Nest.CycleAll (nestAt nestNd)

variable [XHost] (T : TierI)

/-- **The nest cycle from its eight rows**: the seven plain contracts. -/
theorem nest_cycle_rows {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {nd nF nN nK : Nat}
    (rowP : ∀ f, (∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos")) →
      (∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont")) →
      (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    (rowD : ∀ f, (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos") →
      (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields"))
    (rowS : ∀ f, (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields") →
      (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors"))
    (rowR : (∀ f, (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields")) →
      (ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors"))
    (rowF : ∀ f, (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") →
      (nfCf T nF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (rowN : ∀ f, (nfCf T nF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame") →
      (ncnCf T nN f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new"))
    (rowK : ∀ f, (ncnCf T nN f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") →
      (nckCf T nK f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key"))
    (rowC : ∀ f, (nckCf T nK f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") →
      (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont")) :
    (npC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
      (nfdC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
      (ncsC T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") ∧
      (nfC T nF).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
      (ncnC T nN).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
      (nckC T nK).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
      (ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont") :=
  cycleN_meets T (N := nestNd nd nF nN nK) (L := nestAt)
    (cycleN_induct T
      (fun f ih => rowP f (fun g hg => (ih g hg).1) (fun g hg => (ih g hg).2.2.2.2.2.2))
      (fun f _ p => rowD f p)
      (fun f _ _ d => rowS f d)
      (fun f _ _ _ s => rowF f s)
      (fun f _ _ _ _ fr => rowN f fr)
      (fun f _ _ _ _ _ n => rowK f n)
      (fun f _ _ _ _ _ _ k => rowC f k))
    rowR

theorem nest_cycle_all {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd nF nN nK cD cS : Nat)
    (hnd : nd + 128 ≤ cStackSlack) (hcD : cD + 128 ≤ cStackSlack) (hcS : cS + 112 ≤ cStackSlack)
    (hnK : 72 ≤ nK) (hnN : nN + 80 ≤ cStackSlack)
    (hfvD : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cD).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin1D : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cD).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL cS).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T cS).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T cS).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T cS).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0
      (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cS).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T cS).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (hki : ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (rowP : ∀ f, (∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos")) →
      (∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont")) →
      (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    (rowF : ∀ f, (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") →
      (nfCf T nF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (rowN : ∀ f, (nfCf T nF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame") →
      (ncnCf T nN f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new"))
    (rowC : ∀ f, (nckCf T nK f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") →
      (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    (npC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
      (nfdC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
      (ncsC T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") ∧
      (nfC T nF).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
      (ncnC T nN).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
      (nckC T nK).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
      (ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont") :=
  nest_cycle_rows T rowP
    (fun f p => ib_nest_fields_meets T hk cD nd f hcD hnd p hfvD hin1D)
    (fun f d => CtorsMeets.ib_nest_ctors_nonroot_meets T hk EL nd cS f (by omega) hcS hnn hil hcr hin hes hwf
      hal hct hsu hsl hsf hno hnf K L d)
    (CtorsMeets.ib_nest_ctors_root_meets T hk EL nd cS (by omega) hcS hnn hil hcr hin hes hwf hal hct hsu hsl
      hsf hno hnf K L)
    rowF rowN
    (fun _ n => ContKey.ib_nest_cont_key_meets_fuel T hk hnK hnN hki hdc n)
    rowC

/-- **The nest cycle with `ib_nest_pos` plugged in too**, from `hPos`: frame, cont_new and cont as rows. -/
theorem nest_cycle_allP {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd nF nN nK cP cD cS : Nat)
    (hnd : nd + 128 ≤ cStackSlack) (hcP : 112 + cP ≤ nd) (hcP' : cP + 128 ≤ cStackSlack)
    (hcD : cD + 128 ≤ cStackSlack) (hcS : cS + 112 ≤ cStackSlack)
    (hnK : 72 ≤ nK) (hnN : nN + 80 ≤ cStackSlack)
    (hwh : (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hnoP : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T cP).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfvP : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cP).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1P : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cP).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (habP : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T cP).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpiP : (ConLecheX86.F2.Prove.F11.G4.mkPiK T cP).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hslP : (ConLecheX86.F2.Prove.F11.spineLenK T cP).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsfP : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cP).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hfvD : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cD).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin1D : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cD).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL cS).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T cS).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T cS).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T cS).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0
      (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cS).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T cS).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (hki : ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (rowF : ∀ f, (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") →
      (nfCf T nF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (rowN : ∀ f, (nfCf T nF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame") →
      (ncnCf T nN f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new"))
    (rowC : ∀ f, (nckCf T nK f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") →
      (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    (hPos : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k →
      ∀ (c nd f : Nat), 112 + c ≤ nd → c + 128 ≤ cStackSlack → nd + 112 ≤ cStackSlack →
      (∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos")) →
      (∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont")) →
      (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1") →
      (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill") →
      (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    (npC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
      (nfdC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
      (ncsC T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") ∧
      (nfC T nF).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
      (ncnC T nN).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
      (nckC T nK).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
      (ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont") :=
  nest_cycle_all T hk EL nd nF nN nK cD cS hnd hcD hcS hnK hnN hfvD hin1D hnn hil hcr hin hes hwf hal hct hsu hsl
    hsf hno hnf hki hdc
    (fun f hself hcont => hPos hk cP nd f hcP hcP' (by omega) hself hcont hwh hnoP hfvP hi1P habP hpiP hslP hsfP)
    rowF rowN rowC K L

/-- **The nest cycle with `ib_nest_cont_new` plugged in too**: frame and cont as rows. -/
theorem nest_cycle_allPN {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd nF nN nK cP cD cS ndW ndM ndG : Nat)
    (hnd : nd + 128 ≤ cStackSlack) (hcP : 112 + cP ≤ nd) (hcP' : cP + 128 ≤ cStackSlack)
    (hcD : cD + 128 ≤ cStackSlack) (hcS : cS + 112 ≤ cStackSlack)
    (hnK : 72 ≤ nK) (hnN : nN + 80 ≤ cStackSlack)
    (hwh : (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hnoP : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T cP).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfvP : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cP).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1P : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cP).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (habP : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T cP).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpiP : (ConLecheX86.F2.Prove.F11.G4.mkPiK T cP).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hslP : (ConLecheX86.F2.Prove.F11.spineLenK T cP).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsfP : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cP).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hfvD : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cD).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin1D : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cD).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL cS).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T cS).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T cS).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T cS).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0
      (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cS).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T cS).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (hki : ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (ConLecheX86.F2.Prove.F11.Nest.ContNew.frameMatesKC T ndM).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : ∀ m, (ConLecheX86.F2.Prove.F11.Nest.ContNew.growGroupKC T m ndG).Meets 0
      (Kraken.Labels.label! "ib_nest_grow_group"))
    (hag : (ConLecheX86.F2.Prove.F11.NestSt.acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack) (hnF : nF + 112 ≤ cStackSlack)
    (rowF : ∀ f, (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") →
      (nfCf T nF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (rowC : ∀ f, (nckCf T nK f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") →
      (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    (hPos : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k →
      ∀ (c nd f : Nat), 112 + c ≤ nd → c + 128 ≤ cStackSlack → nd + 112 ≤ cStackSlack →
      (∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos")) →
      (∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont")) →
      (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1") →
      (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill") →
      (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    (npC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
      (nfdC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
      (ncsC T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") ∧
      (nfC T nF).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
      (ncnC T nN).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
      (nckC T nK).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
      (ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont") :=
  nest_cycle_allP T hk EL nd nF nN nK cP cD cS hnd hcP hcP' hcD hcS hnK hnN hwh hnoP hfvP hi1P habP hpiP hslP hsfP
    hfvD hin1D hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf hki hdc rowF
    (fun f hfr => ContNew.ib_nest_cont_new_meets_fuel T hk nN ndW ndM ndG nF f hws hfm hgg hal hfr hdc hag
      hndM hndG hnF)
    rowC hPos K L

/-- **The nest cycle with `ib_nest_frame` assembled too**: cont stays as a row. -/
theorem nest_cycle_allPNF {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd nF nN nK cP cD cS ndW ndM ndG : Nat)
    (hnd : nd + 128 ≤ cStackSlack) (hcP : 112 + cP ≤ nd) (hcP' : cP + 128 ≤ cStackSlack)
    (hcD : cD + 128 ≤ cStackSlack) (hcS : cS + 112 ≤ cStackSlack)
    (hnK : 72 ≤ nK) (hnN : nN + 80 ≤ cStackSlack)
    (hwh : (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hnoP : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T cP).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfvP : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cP).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1P : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cP).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (habP : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T cP).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpiP : (ConLecheX86.F2.Prove.F11.G4.mkPiK T cP).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hslP : (ConLecheX86.F2.Prove.F11.spineLenK T cP).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsfP : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cP).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hfvD : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cD).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin1D : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cD).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL cS).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T cS).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T cS).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T cS).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0
      (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cS).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T cS).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (hki : ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (ConLecheX86.F2.Prove.F11.Nest.ContNew.frameMatesKC T ndM).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : ∀ m, (ConLecheX86.F2.Prove.F11.Nest.ContNew.growGroupKC T m ndG).Meets 0
      (Kraken.Labels.label! "ib_nest_grow_group"))
    (hag : (ConLecheX86.F2.Prove.F11.NestSt.acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack) (hnF : nF + 112 ≤ cStackSlack)
    (hc240 : nd + 240 ≤ cStackSlack)
    (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (hgc : (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T EL nd).Meets 0
      (Kraken.Labels.label! "ib_nest_group_ctors"))
    (hfvF : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hfs : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.frameSortsKC T mode nd).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_sorts"))
    (rowC : ∀ f, (nckCf T nK f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") →
      (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    (hPos : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k →
      ∀ (c nd f : Nat), 112 + c ≤ nd → c + 128 ≤ cStackSlack → nd + 112 ≤ cStackSlack →
      (∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos")) →
      (∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont")) →
      (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1") →
      (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill") →
      (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    (npC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
      (nfdC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
      (ncsC T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") ∧
      (nfC T nF).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
      (ncnC T nN).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
      (nckC T nK).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
      (ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont") :=
  nest_cycle_allPN T hk EL nd nF nN nK cP cD cS ndW ndM ndG hnd hcP hcP' hcD hcS hnK hnN hwh hnoP hfvP hi1P habP
    hpiP hslP hsfP hfvD hin1D hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf hki hdc hws hfm hgg hag hndM
    hndG hnF
    (fun f hcs => ib_nest_frame_meets_of_frl_holes T hk nF nd f EL hc240 hfkc hal hpb hgc hfvF hcs hfs)
    rowC hPos K L

theorem nest_cycle_allPNFC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd nF nN nK cP cD cS ndW ndM ndG : Nat)
    (hnd : nd + 128 ≤ cStackSlack) (hcP : 112 + cP ≤ nd) (hcP' : cP + 128 ≤ cStackSlack)
    (hcD : cD + 128 ≤ cStackSlack) (hcS : cS + 112 ≤ cStackSlack)
    (hnK : 72 ≤ nK) (hnN : nN + 80 ≤ cStackSlack)
    (hwh : (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hnoP : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T cP).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfvP : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cP).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1P : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cP).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (habP : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T cP).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpiP : (ConLecheX86.F2.Prove.F11.G4.mkPiK T cP).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hslP : (ConLecheX86.F2.Prove.F11.spineLenK T cP).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsfP : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cP).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hfvD : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T cD).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin1D : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T cD).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL cS).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T cS).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T cS).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T cS).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0
      (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T cS).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T cS).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T cS).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    (hki : ConLecheX86.Prove.F11.NestSt.keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (ConLecheX86.F2.Prove.F11.NestSt.dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (ConLecheX86.F2.Prove.F11.Nest.ContNew.frameMatesKC T ndM).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : ∀ m, (ConLecheX86.F2.Prove.F11.Nest.ContNew.growGroupKC T m ndG).Meets 0
      (Kraken.Labels.label! "ib_nest_grow_group"))
    (hag : (ConLecheX86.F2.Prove.F11.NestSt.acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack) (hnF : nF + 112 ≤ cStackSlack)
    (hc240 : nd + 240 ≤ cStackSlack)
    (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (hgc : (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T EL nd).Meets 0
      (Kraken.Labels.label! "ib_nest_group_ctors"))
    (hfvF : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hfs : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.frameSortsKC T mode nd).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_sorts"))
    (ndc ndo ndh ndf nda ndi : Nat) (hnC : 112 + (ndc + ndo + ndh + ndf + nda + ndi + nK) ≤ nd)
    (hq : ConLecheX86.F2.Prove.F11.Nest.Cont.QuotSlotF2 T.V) (hpq : ConLecheX86.F2.Prove.F11.Nest.Cont.PinQuotHitF2 T)
    (hctC : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T EL ndc).Meets 0
      (Kraken.Labels.label! "ib_nest_container"))
    (hnoC : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T ndo).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hhlC : (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T ndh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfrC : (ConLecheX86.F2.Prove.F11.fvarRangeK T ndf).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hit : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC T mode ndi).Meets 0
      (Kraken.Labels.label! "ib_nest_inst_type"))
    (hPos : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k →
      ∀ (c nd f : Nat), 112 + c ≤ nd → c + 128 ≤ cStackSlack → nd + 112 ≤ cStackSlack →
      (∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos")) →
      (∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont")) →
      (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1") →
      (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill") →
      (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    (npC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_pos") ∧
      (nfdC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧
      (ncsC T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") ∧
      (nfC T nF).Meets 0 (Kraken.Labels.label! "ib_nest_frame") ∧
      (ncnC T nN).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") ∧
      (nckC T nK).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") ∧
      (ncC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_cont") :=
  nest_cycle_allPNF T hk EL nd nF nN nK cP cD cS ndW ndM ndG hnd hcP hcP' hcD hcS hnK hnN hwh hnoP hfvP hi1P
    habP hpiP hslP hsfP hfvD hin1D hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf hki hdc hws hfm hgg hag
    hndM hndG hnF hc240 hfkc hpb hgc hfvF hfs
    (fun f hck => Cont.ib_nest_cont_meets_fuel T hk nd ndc ndo ndh ndf nda ndi nK f hnC EL hq hpq hctC hnoC hhlC
      hfrC hal hit hck)
    hPos K L

end ConLecheX86.F2.Prove.F11.Nest.CycleAll
