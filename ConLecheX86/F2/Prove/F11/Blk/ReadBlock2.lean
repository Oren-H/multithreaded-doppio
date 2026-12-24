import ConLecheX86.F2.Prove.F11.Blk.ReadBlockGlue2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockEntry2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLoops2
import ConLecheX86.F2.Prove.F11.Blk.RbLoopTl2
import ConLecheX86.F2.Prove.F11.Blk.RbLoopCp2
import ConLecheX86.F2.Prove.F11.Blk.RbLoopCl2
import ConLecheX86.F2.Prove.F11.Blk.RbEndMs2
import ConLecheX86.F2.Prove.F11.Blk.RbEndRs2
import ConLecheX86.F2.Prove.F11.Blk.RbEndTl2
import ConLecheX86.F2.Prove.F11.Blk.RbEndCp2
import ConLecheX86.F2.Prove.F11.Blk.RbLoopRs2
import ConLecheX86.F2.Prove.F11.Blk.TailClEnd2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockComp2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Blk.TailClEnd2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

variable [XHost] (T : TierI)

/-- **`ib_read_block`, the pinned text, from the two open regions**: with the regions of the cuts `rs j w` and
`clEnd ns w` as hypotheses, the text meets `readBlockIC T nd`. -/
theorem ib_read_block_meets_of {k nd : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k)
    (hal : (G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmc : (@memberCountsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_member_counts"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hrs : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (w : RbCut.W T),
      (RbCut.cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.rs j w))
    (hclE : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (ns : List Nat) (w : RbCut.W T),
      (RbCut.cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.clEnd ns w)) :
    (readBlockIC T nd).Meets 0 (Kraken.Labels.label! "ib_read_block") := by
  have hk' : XInfixAt RbCode.code k := RbCode.code_eq_text ▸ hk
  exact RbCut.rb_meets_of T nd (fun a R ra t => RbCut.r_entry T nd hk' hal a R ra t)
    (fun a R ra t m w => RbLoops.r_ms hk' a R ra t m w)
    (fun a R ra t w => RbCut.r_msEnd T nd hk' a R ra t w)
    hrs
    (fun a R ra t w => RbCut.r_rsEnd T nd hk' hmc a R ra t w)
    (fun a R ra t i ns w => RbLoops.r_tl hk' hle a R ra t i ns w)
    (fun a R ra t ns w => RbCut.r_tlEnd T nd hk' a R ra t ns w)
    (fun a R ra t j ns w => RbCut.r_cp T nd hk' a R ra t j ns w)
    (fun a R ra t ns w => RbCut.r_cpEnd T nd hk' a R ra t ns w)
    (fun a R ra t j ns w => RbCut.r_cl T nd hk' a R ra t j ns w hle)
    hclE

namespace RbFinal

/-- **`RunSpec` holds**: it is `readBlock_run` with the same hypotheses in the same order. -/
theorem rb_runspec (nPd : Nat) (block : List CInfoH) : RbTail.RunSpec T.I nPd block := by
  letI : IndCtx RState := T.I
  exact fun _ _ _ _ _ hsplit _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmc htl hcp hcl hsort hz heq hpl hg hrs hel =>
    RbCut.readBlock_run hsplit hmc htl hcp hcl hsort hz heq hpl hg hrs hel

theorem ib_read_block_meets {k nd : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (hal : (G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hrt : (@G0.recTargetC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_rec_target"))
    (hmc : (@memberCountsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_member_counts"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (hsp : (@G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlv : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hpl : (Leaf.paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcg : (@ctorGroupsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon")) :
    (readBlockIC T nd).Meets 0 (Kraken.Labels.label! "ib_read_block") := by
  have hk' : XInfixAt RbCode.code k := RbCode.code_eq_text ▸ hk
  exact ib_read_block_meets_of T hk hal hmc hle
    (fun a R ra t j w => RbRs.r_rs hk' a R ra t j w hrt (by omega))
    (fun a R ra t ns w => RbCut.r_of_runs T nd (fun s hpre m hmem => by
      simp only [RbCut.cuts, Cuts.addr] at hpre hmem ⊢
      exact RbTail.clEnd_runs T hk hnd hsp hz hlv hpl hcg hle hlh han (rb_runspec T a.a.nPd a.a.block)
        (s := { s with dmem := m }) { hpre with } hmem))

end RbFinal

end ConLecheX86.F2.Prove.F11.Blk
