import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockNestCtxDeclKeep
import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Drv.FreshCtors33
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.Prove.F11.KnotKeepM3a
import ConLecheX86.Prove.F11.KnotKeepM3c
import ConLecheX86.F2.Models.AliasMk
import ConLecheX86.F2.Models.AliasSites
import ConLecheX86.F2.Models.AliasInd
import ConLecheX86.F2.Models.AliasRec
import ConLecheX86.F2.Models.AliasBlk
import ConLecheX86.F2.Models.AliasCtor
import ConLecheX86.F2.Models.AliasM3
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockDeclMk

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.DeclKeepAMk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

/-- `substLsNodeW_keepsDecl` at `substLsNodeWMk`. -/
theorem substLsNodeWMk_keepsDecl {st st' : Store} {ks us : List Handle} {ush r : Handle} {D : Flags}
    (hr : substLsNodeWMk st ks us ush = some (r, st')) (hD : flags st = D) : flags st' = D := by
  have hl : ∀ {st r st' D} {l : List Handle}, substLsW ks us st l = some (r, st') → flags st = D → flags st' = D :=
    fun hr hD => substLsW_keepsDecl ks us _ _ _ _ _ hr hD
  have sLlMk : ∀ {st st' : Store} {us : List Handle} {h : Handle} {D : Flags},
      st.internLsMk us = some (h, st') → flags st = D → flags st' = D := fun hr hD => (ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk.internMk_flags hr).trans hD
  unfold substLsNodeWMk at hr
  repeat' (first
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*])

variable (T : TierI)

/-- `dk_intern` at `Ind.internMk`. -/
theorem dk_internMk (v : Node) : DK (@Ind.internMk RState T.I v) := by
  intro σ r σ' h
  unfold Ind.internMk at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : σ.store.internMk v with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk.internMk_flags hfs

theorem dk_internSMk (x : String) : DK (@Ind.internSMk RState T.I x) := dk_internMk T _
theorem dk_internLsNodeMk (us : List Handle) : DK (@Ind.internLsNodeMk RState T.I us) := dk_internMk T _
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internMk)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internSMk)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internLsNodeMk)

/-- `dk_blockRecNameSetOk` at `Ind.blockRecNameSetOkMk`. -/
theorem dk_blockRecNameSetOkMk (ms : List MemberShape) (recs : List RecShape) :
    DK (@blockRecNameSetOkMk RState T.I ms recs) := by
  unfold blockRecNameSetOkMk; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockRecNameSetOkMk)

/-- `dk_targetRecPins` at `Ind.targetRecPinsMk`. -/
theorem dk_targetRecPinsMk (p : BlockShape) (block : List CInfoH) : DK (@targetRecPinsMk RState T.I p block) := by
  unfold targetRecPinsMk; dkA

end ConLecheX86.Prove.F11.DeclKeepAMk

namespace ConLecheX86.Prove.F11.Drv.DeclKeepSharedMk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepRM
open ConLecheX86.Prove.F11.Drv.DeclKeepShared
open ConLecheX86.Prove.F11.DeclKeepAMk

variable (T : TierI)

theorem dk_paramLevelsMk (lps : List Handle) : DK (@paramLevelsMk RState T.I lps) := by
  unfold paramLevelsMk
  exact DK.bind (dk_of_declKeep T (@ConLecheX86.Prove.F11.Blk.ReadBlockDecl.dk_paramLevels_go RState T.I
      (ConLecheX86.Prove.F11.Blk.ReadBlockDecl.stLaws_T T) lps))
    (fun _ => dk_internLsNodeMk T _)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_paramLevelsMk)

/-- `dk_structCtorResidOk` at `Ind.structCtorResidOkMk`. -/
theorem dk_structCtorResidOkMk (hT : KeepsFlags T) (Ty : Handle) (lps : List Handle)
    (nP o nIdx : Nat) (cbody : Handle) :
    DK (@structCtorResidOkMk RState T.I Ty lps nP o nIdx cbody) := by
  unfold structCtorResidOkMk; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structCtorResidOkMk)

/-- `dk_checkSumCtor` at `Ind.checkSumCtorMk`. -/
theorem dk_checkSumCtorMk (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvC : CValH)
    (nF : Nat) (cvTa : CValH) :
    DK (@checkSumCtorMk RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvC nF cvTa) := by
  unfold checkSumCtorMk; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkSumCtorMk)

end ConLecheX86.Prove.F11.Drv.DeclKeepSharedMk

namespace ConLecheX86.Prove.F11.Drv.DeclKeepPBMk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB
open ConLecheX86.Prove.F11.DeclKeepAMk

variable (T : TierI)

/-- `dk_targetMajorDefault` at `Ind.targetMajorDefaultMk`. -/
theorem dk_targetMajorDefaultMk : DK (@targetMajorDefaultMk RState T.I) := by
  unfold targetMajorDefaultMk pinEmptyLevelsMk; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetMajorDefaultMk)

end ConLecheX86.Prove.F11.Drv.DeclKeepPBMk

namespace ConLecheX86.Prove.F11.Drv.DeclKeepNCMk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepShared
open ConLecheX86.Prove.F11.Drv.DeclKeepNC
open ConLecheX86.Prove.F11.DeclKeepAMk
open ConLecheX86.Prove.F11.Drv.DeclKeepSharedMk

variable (T : TierI)

/-- `dk_nestCtx` at `Ind.BlockShape.nestCtxMk`. -/
theorem dk_nestCtxMk (p : BlockShape) (fvsP : List Handle) :
    DK (@BlockShape.nestCtxMk RState T.I p fvsP) := by
  letI : IndCtx RState := T.I
  unfold BlockShape.nestCtxMk
  dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCtxMk)

/-- `dk_blockNestCtx` at `Ind.blockNestCtxMk`. -/
theorem dk_blockNestCtxMk (p : BlockShape) : DK (@blockNestCtxMk RState T.I p) := by
  letI : IndCtx RState := T.I
  unfold blockNestCtxMk
  dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockNestCtxMk)

end ConLecheX86.Prove.F11.Drv.DeclKeepNCMk

namespace ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeepMk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB
open ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
open ConLecheX86.Prove.F11.DeclKeepAMk

variable (T : TierI)

/-- `dk_classRulesOk` at `Ind.classRulesOkMk`. -/
theorem dk_classRulesOkMk (hT : KeepsFlags T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DK (@classGenRule RState T.I g recCls cvGs rlvls c x))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
    (cvGs : List CValH) (cvR : CValH) (c : Nat) :
    ∀ xs : List ClassCtor, DK (@classRulesOkMk RState T.I mode feR pushed g recCls cvGs cvR c xs) := by
  intro xs
  induction xs with
  | nil => unfold classRulesOkMk; dkA
  | cons x xs ih =>
    unfold classRulesOkMk
    dkA
    all_goals first
      | exact ConLecheX86.Prove.F11.Drv.DeclKeepSharedMk.dk_paramLevelsMk T _
      | exact dk_classRuleOk T hT hALPD hCRF _ _ _ _ _ _
      | dkA

end ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeepMk

namespace ConLecheX86.Prove.F11.Drv.FreshCtors33Mk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.FreshCtors33

variable [X86WP.XHost]

/-- `missIn_checkSumCtor` at `Ind.checkSumCtorMk`. -/
theorem missIn_checkSumCtorMk (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle) (lps : List Handle) (nP nIdx : Nat)
    (resSort : Handle) (isProp large : Bool) (cvC : CValH) (nF : Nat) (cvTa : CValH) :
    MissIn fe [cvC.name]
      (@checkSumCtorMk RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvC nF cvTa) := by
  unfold checkSumCtorMk
  exact MissIn.bind_left (MissIn.ccv T hccv mode fe cvC false false false)

end ConLecheX86.Prove.F11.Drv.FreshCtors33Mk

namespace ConLecheX86.Prove.F11.BlockReadsDeclMk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.DeclKeepAMk

variable (T : TierI)

local macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_viewConst)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_viewLsLen)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepSharedMk.dk_paramLevelsMk)

/-- `dk_ctorLevelsAt` at `Ind.ctorLevelsAtMk`. -/
theorem dk_ctorLevelsAtMk (rl : RecRuleH) (lps : List Handle) : DK (@ctorLevelsAtMk RState T.I rl lps) := by
  unfold ctorLevelsAtMk; dkA

/-- `dk_annWitness` at `Ind.annWitnessMk`. -/
theorem dk_annWitnessMk (fe : EnvV) (D : Handle) : DK (@annWitnessMk RState T.I fe D) := by
  unfold annWitnessMk; dkA

end ConLecheX86.Prove.F11.BlockReadsDeclMk

namespace ConLecheX86.Prove.F11.KnotKeepM3cMk

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c

/-- `kDeclKeep_mkE` at the alias's `mkEMk`. -/
theorem kDeclKeep_mkEMk (v : NodeE) : KDeclKeep (ConLecheX86.Model.mkEMk v) := by
  unfold ConLecheX86.Model.mkEMk; exact kDeclKeep_liftW (fun st a st' hi => ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk.internMk_flags hi)

/-- `kDeclKeep_mkNatLitH` at `mkNatLitHMk`. -/
theorem kDeclKeep_mkNatLitHMk (n : Nat) : KDeclKeep (mkNatLitHMk n) := by
  unfold mkNatLitHMk; exact kDeclKeep_mkEMk _

/-- `kDeclKeep_reduceNatH` at `reduceNatHMk`: the same steps; the
successor's literal through the alias, and the binary operation's literal through `natModZero`'s choice of the two
makers. -/
theorem kDeclKeep_reduceNatHMk {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (e : H) :
    KDeclKeep (reduceNatHMk K fe depth e) := by
  unfold reduceNatHMk
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun v1 => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
      split
      · exact kDeclKeep_pure _
      · split
        · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_natLitV fe)) (fun _ => ?_)
          split
          · refine kDeclKeep_bind (hK.whnf depth _) (fun w => ?_)
            refine kDeclKeep_bind (kDeclKeep_rawNatLitH fe w) (fun o => ?_)
            split
            · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
              split
              · exact kDeclKeep_failE _
              · exact kDeclKeep_bind (kDeclKeep_mkNatLitHMk _) (fun _ => kDeclKeep_pure _)
            · exact kDeclKeep_pure _
          · exact kDeclKeep_pure _
        · exact kDeclKeep_reduceByteH hK fe depth e
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
        split
        · exact kDeclKeep_pure _
        · split
          · refine kDeclKeep_bind (hK.whnf depth _) (fun w1 => ?_)
            refine kDeclKeep_bind (kDeclKeep_rawNatLitH fe w1) (fun o1 => ?_)
            split
            · refine kDeclKeep_bind (hK.whnf depth _) (fun w2 => ?_)
              refine kDeclKeep_bind (kDeclKeep_rawNatLitH fe w2) (fun o2 => ?_)
              split
              · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
                split
                · exact kDeclKeep_failE _
                · split
                  ·
                    split <;> split <;> first
                      | exact kDeclKeep_failE _
                      | with_reducible exact kDeclKeep_bind (kDeclKeep_mkNatLitH _) (fun _ => kDeclKeep_pure _)
                      | with_reducible exact kDeclKeep_bind (kDeclKeep_mkNatLitHMk _) (fun _ => kDeclKeep_pure _)
                  · refine kDeclKeep_bind kDeclKeep_lsNil (fun u => ?_)
                    exact kDeclKeep_bind (kDeclKeep_mkConstWk fe _ u) (fun _ => kDeclKeep_pure _)
              · exact kDeclKeep_pure _
            · exact kDeclKeep_pure _
          · exact kDeclKeep_reduceByteH hK fe depth e
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

end ConLecheX86.Prove.F11.KnotKeepM3cMk

namespace ConLecheX86.Prove.F11.KnotKeepM3aMk

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepM3a

/-- `kDeclKeep_Red_mkE` at the alias's `Red.mkEMk`. -/
theorem kDeclKeep_Red_mkEMk (v : NodeE) : KDeclKeep (Red.mkEMk v) := by
  unfold Red.mkEMk; exact kDeclKeep_runW (fun st a st' hi => ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk.internMk_flags hi)

/-- `kDeclKeep_Red_natLitToCtor` at `Red.natLitToCtorMk`. -/
theorem kDeclKeep_Red_natLitToCtorMk (n : Nat) : KDeclKeep (Red.natLitToCtorMk n) := by
  unfold Red.natLitToCtorMk
  split
  · exact kDeclKeep_Red_const0 _
  · refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
    exact kDeclKeep_bind (kDeclKeep_Red_mkEMk _) (fun _ => kDeclKeep_Red_mkApp _ _)

end ConLecheX86.Prove.F11.KnotKeepM3aMk
