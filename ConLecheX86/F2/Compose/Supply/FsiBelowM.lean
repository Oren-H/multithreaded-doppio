import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Compose.Closed.PartIotaRec
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Values.F7iCalleesC3
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.StuckIrrel
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Hand.Lx.KIlpX
import ConLecheX86.Hand.Lx.EnvFindP

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F7 (KnotBelow KnotMeets armC isPropC mkFVarK inst1K instLPK instRevRangeK
  prepareMajorC iotaRecC)
open ConLecheX86.Compose.Supply (cNeed)

namespace ConLecheX86.F2.Compose.Supply.FsiBelowM

/-! ## The types of the named hypotheses -/

abbrev EnvFindTableMeets (ro : Program) : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro],
    ConLecheX86.Text.F2.fn.env_find_table <:+: ConLecheX86.Text.Version29.code →
    ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table")

/-- `env_find` in the form `EnvFindP.envFindPC` (`envFindC` and the entry's register on a hit at depth 0) at
its placement in the host, in the shape of `EnvFindMeets`. -/
abbrev EnvFindPMeets (ro : Program) : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro],
    ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version29.code →
    ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find")

section Hyps

variable [XHost]

abbrev IsPropTypeClosedM : Prop :=
  ∀ (V : Views) (M : LMap) {k : Nat} (n : Nat), XInfixAt ConLecheX86.Text.F2.fn.is_prop_type k →
    KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot n →
    ∀ {ke ks kl ksu kls klm kli klz kg kp kgf : Nat},
    XInfixAt ConLecheX86.Text.Version29.fn.lvl_equiv ke →
    XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify ks →
    XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl →
    XInfixAt ConLecheX86.Text.Version29.fn.lvl_subst ksu →
    XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lsucc kls →
    XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lmax klm →
    XInfixAt ConLecheX86.Text.Version29.fn.st_mk_limax kli →
    XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lzero klz →
    XInfixAt ConLecheX86.Text.F2.fn.leqv_get kg →
    XInfixAt ConLecheX86.Text.F2.fn.leqv_put kp →
    XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kgf →
    (isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "is_prop_type")

abbrev StructUnitCertOfM : Prop :=
  ∀ (V : Views) (M : LMap) {k kl : Nat}, XInfixAt ConLecheX86.Text.F2.fn.struct_unit_cert k →
    XInfixAt ConLecheX86.Text.Version29.fn.unit_like_loop kl → ∀ (n : Nat),
    KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot n →
    ∀ {ng : Nat}, ng + 512 ≤ ConLecheX86.Prove.F7.cStackSlack →
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) ng).Meets 0 (Kraken.Labels.label! "pm_get") →
    ∀ {np : Nat}, np + 512 ≤ ConLecheX86.Prove.F7.cStackSlack →
    (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) np).Meets 0 (Kraken.Labels.label! "pm_put") →
    ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find") →
    ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") →
    ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) →
    (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) cNeed).Meets 0
      (Kraken.Labels.label! "ctx_open") →
    (inst1K (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m") →
    (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 48).Meets 0
      (Kraken.Labels.label! "inst_lparams_x") →
    (instRevRangeK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) cNeed).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") →
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
    ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
    (isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "is_prop_type") →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.structUnitCertHF2
      n).Meets 0 (Kraken.Labels.label! "struct_unit_cert")

/-- `ctx_open` at the map's knot view, and that the view says nothing of what stands open. -/
abbrev CtxOpenC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views),
    ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) ∧
      (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) cNeed).Meets 0 (Kraken.Labels.label! "ctx_open")

/-- The pair memo's `pm_get` and `pm_put` at the map's knot view with their rooms: the unit-like test keeps its answers there. -/
abbrev PairMemoC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views),
    ∃ ng np : Nat, ng + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ np + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) ng).Meets 0 (Kraken.Labels.label! "pm_get") ∧
      (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) np).Meets 0 (Kraken.Labels.label! "pm_put")

abbrev Inst1KC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] {M : LMap} {Lb : Nat}, M.Is Lb →
    ∀ {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (_V : Views),
    (inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) cNeed).Meets 0 (Kraken.Labels.label! "inst1_m")

/-- `inst_lparams_x` in the knot form `LxK.instLPXK` at the map's whole view at need 48, at every map and laws. -/
abbrev InstLPXKC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
    (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) 48).Meets 0
      (Kraken.Labels.label! "inst_lparams_x")

abbrev InstRevRangeKC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (_V : Views),
    (instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m")

abbrev PrepareMajorF2 (M : LMap) (V : Views) : Prop :=
  ∀ f : Nat, KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (f + 1) →
    (prepareMajorC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot f).Meets 0
      (Kraken.Labels.label! "prepare_major")

abbrev IotaRecF2 (M : LMap) (V : Views) : Prop :=
  ∀ f : Nat, KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (f + 1) →
    (iotaRecC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot f).Meets 0
      (Kraken.Labels.label! "iota_rec")

abbrev PrepareMajorBelowM (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) (V : Views) {Lb : Nat}, M.Is Lb → ∀ (n : Nat),
    KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
      V.Knot (n + 1) →
    (prepareMajorC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "prepare_major")

abbrev StuckIrrelOfM : Prop :=
  ∀ (V : Views) (M : LMap) {k : Nat} (n : Nat), XInfixAt ConLecheX86.Text.Version29.fn.stuck_irrel k →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.recEtaCertHF2
      n).Meets 0 (Kraken.Labels.label! "rec_eta_cert") →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.structEtaCertHF2
      n).Meets 0 (Kraken.Labels.label! "struct_eta_cert") →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.structUnitCertHF2
      n).Meets 0 (Kraken.Labels.label! "struct_unit_cert") →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot
      ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel") →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.stuckIrrelHF2
      n).Meets 0 (Kraken.Labels.label! "stuck_irrel")

abbrev IotaRecC3M (ro : Program) (IotaRecOutM2 : LMap → Views → Prop) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) (V : Views), IotaRecOutM2 M V → PrepareMajorF2 M V →
    IotaRecF2 M V

abbrev RecEtaCertC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views), IotaRecF2 M V →
    ∀ (n : Nat), KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (n + 1) →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.recEtaCertHF2
      n).Meets 0 (Kraken.Labels.label! "rec_eta_cert")

abbrev StructEtaCertC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views) (n : Nat),
    KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot n →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.structEtaCertHF2
      n).Meets 0 (Kraken.Labels.label! "struct_eta_cert")

abbrev ProofIrrelC3M (ro : Program) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views) (n : Nat),
    KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (n + 1) →
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot
      ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel")

abbrev IotaRecOutMC3 (ro : Program) (IotaRecOutM2 : LMap → Views → Prop) : Prop :=
  ∀ [HostOf ConLecheX86.Text.Version29.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views), IotaRecOutM2 M V

end Hyps

variable [XHost]

/-! ## The five theorems -/

theorem isProp_belowC3M {ro : Program}
    (is_prop_type_closedM : IsPropTypeClosedM)
    [HostOf ConLecheX86.Text.Version29.code ro]
    (M : LMap) (V : Views) (m : Nat)
    (hB : KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (m + 1)) :
    (isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot m).Meets 0
      (Kraken.Labels.label! "is_prop_type") := by
  have P := ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecPlaced_c3
  have Q := ConLecheX86.F2.Compose.Closed.PartIotaRec.iotaRecMore_c3
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ro) P.su
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ro) P.ls
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ro) P.lm
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ro) P.li
  obtain ⟨_, p_lz⟩ := HostOf.placed (ro := ro) P.lz
  obtain ⟨_, p_eqv⟩ := HostOf.placed (ro := ro) P.eqv
  obtain ⟨_, p_simp⟩ := HostOf.placed (ro := ro) P.lsimp
  obtain ⟨_, p_leq⟩ := HostOf.placed (ro := ro) P.lleq
  obtain ⟨_, p_get⟩ := HostOf.placed (ro := ro) P.get
  obtain ⟨_, p_put⟩ := HostOf.placed (ro := ro) P.put
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ro) P.gf
  obtain ⟨_, p_ipt⟩ := HostOf.placed (ro := ro) Q.ipt
  exact is_prop_type_closedM V M m p_ipt (hB m (Nat.lt_succ_self m))
    p_eqv p_simp p_leq p_su p_ls p_lm p_li p_lz p_get p_put p_gf

theorem structUnitCert_belowC3M {ro : Program}
    (is_prop_type_closedM : IsPropTypeClosedM)
    (structUnitCert_ofM : StructUnitCertOfM)
    (ctxOpen_c3M : CtxOpenC3M ro) (pairMemo_c3M : PairMemoC3M ro)
    (inst1K_c3M : Inst1KC3M ro) (instLPXK_c3M : InstLPXKC3M ro) (instRevRangeK_c3M : InstRevRangeKC3M ro)
    (env_find_meets : EnvFindPMeets ro) (env_find_table_meets : EnvFindTableMeets ro)
    [HostOf ConLecheX86.Text.Version29.code ro]
    {M : LMap} {Lb : Nat} (hM : M.Is Lb) (V : Views) (n : Nat)
    (hB : KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (n + 1)) :
    (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.structUnitCertHF2
      n).Meets 0 (Kraken.Labels.label! "struct_unit_cert") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_struct_unit_cert
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_unit_like_loop
  obtain ⟨hV, hfv⟩ := ctxOpen_c3M M hM V
  obtain ⟨ng, np, hng, hnp, hpg, hpp⟩ := pairMemo_c3M M hM V
  exact structUnitCert_ofM V M hk hkl n (hB n (Nat.lt_succ_self n)) hng hpg hnp hpp
    (env_find_meets ConLecheX86.F2.Compose.Values.F7iCalleesC3.f2_env_find_infix)
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFindTable_c3 (ro := ro) env_find_table_meets)
    hV hfv
    (inst1K_c3M hM V.WL V)
    (instLPXK_c3M M V.WL)
    (instRevRangeK_c3M M V.WL V)
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineLen_c3 (ro := ro))
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineFill_c3 (ro := ro))
    (isProp_belowC3M (ro := ro) is_prop_type_closedM M V n hB)

theorem fsi_slotC3M_below {ro : Program} {IotaRecOutM2 : LMap → Views → Prop}
    (is_prop_type_closedM : IsPropTypeClosedM)
    (structUnitCert_ofM : StructUnitCertOfM)
    (ctxOpen_c3M : CtxOpenC3M ro) (pairMemo_c3M : PairMemoC3M ro)
    (inst1K_c3M : Inst1KC3M ro) (instLPXK_c3M : InstLPXKC3M ro) (instRevRangeK_c3M : InstRevRangeKC3M ro)
    (env_find_meets : EnvFindPMeets ro) (env_find_table_meets : EnvFindTableMeets ro)
    (stuckIrrel_ofM : StuckIrrelOfM)
    (iotaRec_c3M : IotaRecC3M ro IotaRecOutM2)
    (recEtaCert_c3M : RecEtaCertC3M ro)
    (structEtaCert_c3M : StructEtaCertC3M ro)
    (proofIrrel_c3M : ProofIrrelC3M ro)
    {M : LMap} {Lb : Nat} (hM : M.Is Lb) (V : Views)
    (oI : IotaRecOutM2 M V) (hpm : PrepareMajorF2 M V) :
    ∀ [HostOf ConLecheX86.Text.Version29.code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version29.fn.stuck_irrel k →
      KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (n + 1) →
      (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.stuckIrrelHF2
        n).Meets 0 (Kraken.Labels.label! "stuck_irrel") := by
  intro _ k n _ hB
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_stuck_irrel
  exact stuckIrrel_ofM V M n hk
    (recEtaCert_c3M M hM V (iotaRec_c3M M V oI hpm) n hB)
    (structEtaCert_c3M M hM V n (hB n (Nat.lt_succ_self n)))
    (structUnitCert_belowC3M (ro := ro) is_prop_type_closedM structUnitCert_ofM ctxOpen_c3M pairMemo_c3M inst1K_c3M instLPXK_c3M
      instRevRangeK_c3M env_find_meets env_find_table_meets hM V n hB)
    (proofIrrel_c3M M hM V n hB)

theorem prepareMajor_c3M {ro : Program}
    (prepare_major_belowM : PrepareMajorBelowM ro)
    [HostOf ConLecheX86.Text.Version29.code ro]
    {M : LMap} {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    PrepareMajorF2 M V :=
  fun f hb => prepare_major_belowM M V hM f hb

theorem fsi_slotC3M_belowFree {ro : Program} {IotaRecOutM2 : LMap → Views → Prop}
    (is_prop_type_closedM : IsPropTypeClosedM)
    (structUnitCert_ofM : StructUnitCertOfM)
    (ctxOpen_c3M : CtxOpenC3M ro) (pairMemo_c3M : PairMemoC3M ro)
    (inst1K_c3M : Inst1KC3M ro) (instLPXK_c3M : InstLPXKC3M ro) (instRevRangeK_c3M : InstRevRangeKC3M ro)
    (env_find_meets : EnvFindPMeets ro) (env_find_table_meets : EnvFindTableMeets ro)
    (stuckIrrel_ofM : StuckIrrelOfM)
    (iotaRec_c3M : IotaRecC3M ro IotaRecOutM2)
    (recEtaCert_c3M : RecEtaCertC3M ro)
    (structEtaCert_c3M : StructEtaCertC3M ro)
    (proofIrrel_c3M : ProofIrrelC3M ro)
    (iotaRecOutM_c3 : IotaRecOutMC3 ro IotaRecOutM2)
    (prepare_major_belowM : PrepareMajorBelowM ro)
    {M : LMap} {Lb : Nat} (hM : M.Is Lb) (V : Views) :
    ∀ [HostOf ConLecheX86.Text.Version29.code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version29.fn.stuck_irrel k →
      KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot (n + 1) →
      (armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) V.Knot ConLecheX86.Model.M3c.stuckIrrelHF2
        n).Meets 0 (Kraken.Labels.label! "stuck_irrel") := by
  intro _ k n hk hB
  exact fsi_slotC3M_below (ro := ro) (IotaRecOutM2 := IotaRecOutM2) is_prop_type_closedM structUnitCert_ofM
    ctxOpen_c3M pairMemo_c3M inst1K_c3M instLPXK_c3M instRevRangeK_c3M env_find_meets env_find_table_meets stuckIrrel_ofM iotaRec_c3M recEtaCert_c3M structEtaCert_c3M
    proofIrrel_c3M hM V (iotaRecOutM_c3 M hM V) (prepareMajor_c3M (ro := ro) prepare_major_belowM hM V) n hk hB

end ConLecheX86.F2.Compose.Supply.FsiBelowM
