import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.Iota

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.M3aShared
open ConLecheX86.F2.Prove.F11.Strict.PropPW
open ConLecheX86.F2.Prove.F11.Strict.Iota

namespace ConLecheX86.F2.Prove.F11.Strict.WhnfCore

variable {dd : Nat}

set_option maxHeartbeats 2000000 in
theorem st_whnfAppF {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e : Handle) (args : Array Handle) : ∀ (n i : Nat) (v : Handle), args.size - i ≤ n →
    St d (whnfAppHF2 fe eager K d e v args i) := by
  intro n
  induction n with
  | zero =>
    intro i v hn
    unfold whnfAppHF2
    split
    · rename_i hi; exact absurd hi (by lia)
    · exact st_pure _
  | succ n ih =>
    intro i v hn
    unfold whnfAppHF2
    try simp only []
    repeat' (first
      | first
          | with_reducible exact st_pure _
          | with_reducible exact st_throw _
          | with_reducible exact M3c.st_Red_mkE _
          | with_reducible exact M3c.st_Red_mkApp _ _
          | with_reducible exact rd_Red_isStuckHead _
          | with_reducible exact rd_Red_view _
          | with_reducible exact rd_Red_appFn _
          | with_reducible exact rd_Red_appArgs _
          | with_reducible exact rd_Red_appArgsArr _
          | with_reducible exact rd_Red_lsLen _
          | with_reducible exact rd_Red_lsView _
          | with_reducible exact rd_Red_numArgs _
          | with_reducible exact rd_Red_findC _ _
          | with_reducible exact rd_Red_findProj _ _ _
          | with_reducible exact rd_Red_findTable _ _
          | with_reducible exact rd_Red_strOf _
          | with_reducible exact st_fabGuardD _ _ _
          | with_reducible exact rd_Red_zeronessNeverD _
          | with_reducible exact rd_formerResSortH _
          | with_reducible exact rd_ctorViewH _ _
          | with_reducible exact rd_ctorFamilyH _ _
          | with_reducible exact rd_rulesNeverZeroH _ _
          | with_reducible exact rd_iotaNoCertH _ _ _ _
          | with_reducible refine st_get_bind ?_ (fun _ => ?_)
          | exact fun _ => rfl
          | with_reducible exact M3a.st_Red_nameH _
          | with_reducible exact M3c.st_Red_mkAppN _ _
          | with_reducible exact M3a.st_Red_mkAppRange _ _ _ _
          | with_reducible exact M3a.st_Red_strLitH _
          | with_reducible exact M3a.st_Red_natLitH _
          | with_reducible exact M3a.st_Red_strLitToCtor _
          | with_reducible exact M3a.st_Red_natLitToCtor _
          | with_reducible exact M3aShared.st_Red_zeroL
          | with_reducible exact st_Red_fueled _
          | with_reducible exact M3aShared.st_Red_instLPH _ _ _
          | with_reducible exact M3aShared.st_Red_substLH _ _ _
          | with_reducible exact M3aShared.st_Red_substLsH _ _ _
          | with_reducible exact M3aShared.st_Red_instSpineH _ _ _
          | with_reducible exact M3aShared.st_Red_piResidualH _ _
          | with_reducible exact M3c.st_Red_instRev _ _ _
          | with_reducible exact M3c.st_Red_inst1 _ _ _
          | with_reducible exact Infer.st_instListH _ _ _
          | with_reducible exact M3a.st_isEquivLH _ _
          | with_reducible exact st_isEquivListLH _ _
          | with_reducible exact st_isNatSuccAppH _
          | with_reducible exact st_spineArgH _ _
          | with_reducible exact st_projNodesH _ _ _
          | with_reducible exact st_paramLs _
          | with_reducible exact st_pinArgsH _ _ _ _ _
          | with_reducible exact st_litToCtorIfNatH _ _ _
          | with_reducible exact PropPW.st_instLevelParamsH _ _ _
          | with_reducible exact st_constTyAtFH _ (st_constTyCompute _) _
          | with_reducible exact st_ruleBodyAtH _ (st_ruleBodyCompute _) _
      | with_reducible exact M3a.st_betaPeelH _ _ _ _ _
      | with_reducible exact Iota.st_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
      | exact ih (i + 1) _ (by lia)
      | with_reducible refine st_ite ?_ ?_
      | with_reducible refine st_asks ?_
      | with_reducible refine st_bind ?_ (fun _ => ?_)
      | split)

theorem st_whnfAppH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e v : Handle) (args : Array Handle) (i : Nat) :
    St d (whnfAppHF2 fe eager K d e v args i) :=
  st_whnfAppF hK fe eager d e args (args.size - i) i v (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
theorem st_whnfStuckH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (h e : Handle) : St d (whnfStuckHF2 fe eager K d h e) := by
  unfold whnfStuckHF2
  try simp only []
  repeat' (first
    | first
        | with_reducible exact st_pure _
        | with_reducible exact st_throw _
        | with_reducible exact M3c.st_Red_mkE _
        | with_reducible exact M3c.st_Red_mkApp _ _
        | with_reducible exact rd_Red_isStuckHead _
        | with_reducible exact rd_Red_view _
        | with_reducible exact rd_Red_appFn _
        | with_reducible exact rd_Red_appArgs _
        | with_reducible exact rd_Red_appArgsArr _
        | with_reducible exact rd_Red_lsLen _
        | with_reducible exact rd_Red_lsView _
        | with_reducible exact rd_Red_numArgs _
        | with_reducible exact rd_Red_findC _ _
        | with_reducible exact rd_Red_findProj _ _ _
        | with_reducible exact rd_Red_findTable _ _
        | with_reducible exact rd_Red_strOf _
        | with_reducible exact st_fabGuardD _ _ _
        | with_reducible exact rd_Red_zeronessNeverD _
        | with_reducible exact rd_formerResSortH _
        | with_reducible exact rd_ctorViewH _ _
        | with_reducible exact rd_ctorFamilyH _ _
        | with_reducible exact rd_rulesNeverZeroH _ _
        | with_reducible exact rd_iotaNoCertH _ _ _ _
        | with_reducible refine st_get_bind ?_ (fun _ => ?_)
        | exact fun _ => rfl
        | with_reducible exact M3a.st_Red_nameH _
        | with_reducible exact M3c.st_Red_mkAppN _ _
        | with_reducible exact M3a.st_Red_mkAppRange _ _ _ _
        | with_reducible exact M3a.st_Red_strLitH _
        | with_reducible exact M3a.st_Red_natLitH _
        | with_reducible exact M3a.st_Red_strLitToCtor _
        | with_reducible exact M3a.st_Red_natLitToCtor _
        | with_reducible exact M3aShared.st_Red_zeroL
        | with_reducible exact st_Red_fueled _
        | with_reducible exact M3aShared.st_Red_instLPH _ _ _
        | with_reducible exact M3aShared.st_Red_substLH _ _ _
        | with_reducible exact M3aShared.st_Red_substLsH _ _ _
        | with_reducible exact M3aShared.st_Red_instSpineH _ _ _
        | with_reducible exact M3aShared.st_Red_piResidualH _ _
        | with_reducible exact M3c.st_Red_instRev _ _ _
        | with_reducible exact M3c.st_Red_inst1 _ _ _
        | with_reducible exact Infer.st_instListH _ _ _
        | with_reducible exact M3a.st_isEquivLH _ _
        | with_reducible exact st_isEquivListLH _ _
        | with_reducible exact st_isNatSuccAppH _
        | with_reducible exact st_spineArgH _ _
        | with_reducible exact st_projNodesH _ _ _
        | with_reducible exact st_paramLs _
        | with_reducible exact st_pinArgsH _ _ _ _ _
        | with_reducible exact st_litToCtorIfNatH _ _ _
        | with_reducible exact PropPW.st_instLevelParamsH _ _ _
        | with_reducible exact st_constTyAtFH _ (st_constTyCompute _) _
        | with_reducible exact st_ruleBodyAtH _ (st_ruleBodyCompute _) _
    | with_reducible exact Iota.st_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | with_reducible refine st_ite ?_ ?_
    | with_reducible refine st_asks ?_
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

end ConLecheX86.F2.Prove.F11.Strict.WhnfCore
