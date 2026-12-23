import ConLecheX86.F2.Prove.F11.Drv.PartTailAt
import ConLecheX86.F2.Prove.F11.Drv.TailR3At
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR1
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2V
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR3
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Bound
import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.G2.IsRec
import ConLecheX86.F2.Prove.F11.G2.IsRecCuts
import ConLecheX86.F2.Prove.F11.G2.IsRecK
import ConLecheX86.F2.Prove.F11.G2.IsRecR0
import ConLecheX86.F2.Prove.F11.G2.IsRecR1
import ConLecheX86.F2.Prove.F11.G2.IsRecR2
import ConLecheX86.F2.Prove.F11.G2.IsRecR3
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv

variable [XHost]

/-- **`ib_check_block_tail` meets its contract at any record view that unpacks, with the recs call at
`recsCheckIC32`.** -/
theorem ib_check_block_tail_meets_of_view32 (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k)
    (BK : BlockRel) (FA : FlagsView) (V : RecK.ShapeV)
    (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
    (nd nB nI nC nG nR nS nO nT : Nat)
    (hFA : ∀ R b a p, ShapeRd R b a p → FA R a p)
    (hV : ∀ R b a p, ShapeRd R b a p → V.ok p a ∧ (ROAcc R → StreamKCheck.VIn V R p a ∧ V.acc p a))
    (hBK : ∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p)
    (hOV : ∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧ tas.length = tms.length ∧
      (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧ OutAll.OutRep OV gs ows tas tms)
    (hFR : ∀ (σ : RState) fe x R R32 m M rP, KRep (tierE W K I hI hN).V fe x σ → Dgen.TmLiveG σ.store M →
      (∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds) → FR32 σ.store R R32 m M rP)
    (hnd : 32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
      64 + V.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd)
    (h_isRec : (ConLecheX86.F2.Prove.F11.G2.isRecKC (tierE W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (h_flags : (@ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC RState I _).Meets 0 (Kraken.Labels.label! "ib_block_flags_check"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (tierE W K I hI hN).V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (hun : Unpacks PR)
    (h_bound : (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (tierE W K I hI hN) L FA nB).Meets 0 (Kraken.Labels.label! "ib_check_bound"))
    (h_idx : (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (tierE W K I hI hN) L nI).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts"))
    (h_cons : (ConLecheX86.F2.Prove.F11.G2.consEC (tierE W K I hI hN) L nC).Meets 0 (Kraken.Labels.label! "ib_cons_ctors"))
    (h_nested : RecK.nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit"))
    (h_gen : (ConLecheX86.F2.Prove.F11.Dgen.genRecC (tierE W K I hI hN) L nG).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check"))
    (h_kc : (StreamKCheck.kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check"))
    (h_crb : (crbIC (tierE W K I hI hN) nR).Meets 0 (Kraken.Labels.label! "ib_cons_recs_bare"))
    (h_out : (OutAll.roC OV).Meets 0 (Kraken.Labels.label! "ib_rule_out_all"))
    (h_recs : (recsCheckIC32 (tierE W K I hI hN) FR32 nS).Meets 0 (Kraken.Labels.label! "ib_stream_recs_check"))
    (h_pop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) nO).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (h_tab : (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (tierE W K I hI hN) nT).Meets 0 (Kraken.Labels.label! "ib_check_tables")) :
    (tailXC (tierE W K I hI hN) L PR TailPL TabsQV BK nd).Meets 0
      (Kraken.Labels.label! "ib_check_block_tail") := by
  have hc : XInfixAt ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode.code k := ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode.code_eq_text ▸ hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hnd
  have hLK : ∀ fe x σ, KRep (tierE W K I hI hN).V fe x σ →
      G2.LookupOK σ.store fe ∧ ∃ img e, F2.Prove.Env.EnvRep σ.store fe img e := fun fe x σ h => by
    have hE : EnvOKW fe σ.store x.img x.env := h.2.2.1
    exact ⟨tail_lookupOK_of_envOKW hE, x.img, x.env, hE.rep⟩
  exact tail_meets_w_of_r3 W K I hI hN hk BK FA V (fun w s R m M rP => FR32 s R w.Rn32 m M rP) OV
    nd nB nI nC nG nR hFA hV hOV
    (fun w σ fe x R m M rP hrep hlive hfire => hFR σ fe x R w.Rn32 m M rP hrep hlive hfire)
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h_isRec h_flags L PR hun h_bound h_idx h_cons h_nested h_gen h_kc h_crb h_out
    (fun w a R ra t g hpk => r_recs_at (tierE W K I hI hN) hc L PR TailPL BK FR32 nd nS nO nT hBK h9 h10 h11
      h_recs h_pop h_tab hLK w a R ra t g hpk)

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

variable [XHost]

theorem ib_check_block_tail_meets_G32 (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k)
    (BK : BlockRel) (FA : FlagsView) (V : RecK.ShapeV)
    (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
    (nd nB nI nC nG nR nS nO nT : Nat)
    (hFA : ∀ R b a p, ShapeRd R b a p → FA R a p)
    (hV : ∀ R b a p, ShapeRd R b a p → V.ok p a ∧ (ROAcc R → StreamKCheck.VIn V R p a ∧ V.acc p a))
    (hBK : ∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p)
    (hOV : ∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧ tas.length = tms.length ∧
      (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧ OutAll.OutRep OV gs ows tas tms)
    (hFR : ∀ (σ : RState) fe x R R32 m M rP, KRep (tierE W K I hI hN).V fe x σ → Dgen.TmLiveG σ.store M →
      (∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds) → FR32 σ.store R R32 m M rP)
    (hnd : 32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
      64 + V.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd)
    (h_isRec : (ConLecheX86.F2.Prove.F11.G2.isRecKC (tierE W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (h_flags : (@ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC RState I _).Meets 0 (Kraken.Labels.label! "ib_block_flags_check"))
    (h_bound : (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (tierE W K I hI hN) (envLinkE W) FA nB).Meets 0
      (Kraken.Labels.label! "ib_check_bound"))
    (h_idx : (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (tierE W K I hI hN) (envLinkE W) nI).Meets 0
      (Kraken.Labels.label! "ib_check_idx_sorts"))
    (h_cons : (ConLecheX86.F2.Prove.F11.G2.consEC (tierE W K I hI hN) (envLinkE W) nC).Meets 0 (Kraken.Labels.label! "ib_cons_ctors"))
    (h_nested : RecK.nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit"))
    (h_gen : (ConLecheX86.F2.Prove.F11.Dgen.genRecC (tierE W K I hI hN) (envLinkE W) nG).Meets 0
      (Kraken.Labels.label! "ib_gen_rec_check"))
    (h_kc : (StreamKCheck.kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check"))
    (h_crb : (crbIC (tierE W K I hI hN) nR).Meets 0 (Kraken.Labels.label! "ib_cons_recs_bare"))
    (h_out : (OutAll.roC OV).Meets 0 (Kraken.Labels.label! "ib_rule_out_all"))
    (h_recs : (recsCheckIC32 (tierE W K I hI hN) FR32 nS).Meets 0 (Kraken.Labels.label! "ib_stream_recs_check"))
    (h_pop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) nO).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (h_tab : (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (tierE W K I hI hN) nT).Meets 0 (Kraken.Labels.label! "ib_check_tables"))
    (FAp : FlagsView) :
    (tailEC W K I hI hN (PassRecG FAp) TailPL TabsQV BK nd).Meets 0 (Kraken.Labels.label! "ib_check_block_tail") :=
  CheckBlockTail.ib_check_block_tail_meets_of_view32 W K I hI hN hk BK FA V FR32 OV nd nB nI nC nG nR nS nO nT hFA hV
    hBK hOV hFR hnd h_isRec h_flags (envLinkE W) (PassRecG FAp) (ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PassRecG.unpacks FAp) h_bound h_idx
    h_cons h_nested h_gen h_kc h_crb h_out h_recs h_pop h_tab

end ConLecheX86.F2.Prove.F11.Drv
