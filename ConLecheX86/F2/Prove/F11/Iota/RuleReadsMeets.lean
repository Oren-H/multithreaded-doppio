import ConLecheX86.F2.Prove.F11.Iota.RuleReadsChain
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

theorem code_eq_text : ConLecheX86.Prove.F11.Iota.RuleReads.code = ConLecheX86.Text.F2.fn.ib_rule_reads := by rfl

variable [XHost] (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V)

/-- **`ib_rule_reads` meets `ruleReadsK`**, its code placed anywhere in any host program: the two regions of the
cut table, entered at `ib_rule_reads`. -/
theorem rule_reads_meets_code {k : Nat} (hk : XInfixAt RuleReads.code k) (nd ndc : Nat) (hnd : 160 + ndc ≤ nd)
    (hpo : (iotaPartsOfK T ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpa : (iotaPartsAtK T L ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_at"))
    (hpr : (iotaPartsRelK T L ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_rel"))
    :
    (ruleReadsK T L nd).Meets 0 (Kraken.Labels.label! "ib_rule_reads") := by
  intro x R ra t hcall hargs hacc hstk
  have hw0 : 0 < x.rt.toNat := (id hargs).2.2.1
  have hwf := (id hargs).2.2.2.1
  have hbal : x.a.base.toNat % 8 = 0 := (id hargs).2.2.2.2.1
  have hbnw : x.a.base.toNat + 8 * x.a.ws.length ≤ 2 ^ 64 := (id hargs).2.2.2.2.2.1
  have hrbsz := (id hargs).2.2.2.2.2.2.1
  have hwslen := (id hargs).2.2.2.2.2.2.2.1
  have hpal := (id hargs).2.2.2.2.2.2.2.2.1
  have hctyp := (id hargs).2.2.2.2.2.2.2.2.2
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal16, hdf, -⟩ := hcall
  refine (cuts T L nd x R ra t).runs_label (fun i => ?_) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal16, hargs, hacc⟩ ?_
  · cases i with
    | entry => exact r_entry T L hk nd ndc hnd x R ra t
    | nidx rla r0 =>
      exact r_nidx T L hk nd ndc hnd hpo hef hpa hpr x R ra t rla r0 hw0 hpal hwf hbal hbnw
        hrbsz hwslen hctyp
  ·
    have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
        ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
          ((x.a.base ↦₆₄* x.a.ws) ∗ emp) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
    rw [memRegion_zero, emp_sepConj, sepConj_emp] at hmem'
    show SepProp.Satisfies _ _
    first | exact hmem' | xsep hmem'

/-- **`ib_rule_reads` meets `ruleReadsK`** on the pinned text, placed anywhere in any host program:
given its four callees' contracts at their labels, a call with the arguments of `sigRRk` (the REC CREC of `ci`
at `rdi` with its list base `rbp`, its rule `i`, the IotaRec record or 0 in `rdx`, and the rule's constructor
name a NAME node of the store) returns with `rax` the model's answer `ruleReads fe ci.cv rr (IR.mI ci)
(IR.rP ci) i rl`, the store extended, the environment's image unchanged, the W_IB room given back as it was,
and the System V registers kept; or it gives up where a callee gave up. -/
theorem ib_rule_reads_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rule_reads k) (nd ndc : Nat) (hnd : 160 + ndc ≤ nd)
    (hpo : (iotaPartsOfK T ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpa : (iotaPartsAtK T L ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_at"))
    (hpr : (iotaPartsRelK T L ndc).Meets 0 (Kraken.Labels.label! "ib_iota_parts_rel"))
    :
    (ruleReadsK T L nd).Meets 0 (Kraken.Labels.label! "ib_rule_reads") :=
  rule_reads_meets_code T L (code_eq_text ▸ hk) nd ndc hnd hpo hef hpa hpr

end ConLecheX86.F2.Prove.F11.Iota.RuleReads
