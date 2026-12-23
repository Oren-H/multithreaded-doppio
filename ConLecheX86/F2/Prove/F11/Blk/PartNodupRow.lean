import ConLecheX86.F2.Prove.F11.Blk.CrossFormerCtor
import ConLecheX86.F2.Prove.F11.Blk.NodupCross
import ConLecheX86.F2.Prove.F11.Blk.StepFreshNames
import ConLecheX86.F2.Prove.F11.Drv.MissRecsGrown
import ConLecheX86.F2.Prove.F11.Drv.RecsTailTie
import ConLecheX86.F2.Prove.F11.Drv.FreshProducer
import ConLecheX86.Prove.F11.Drv.PartNameNodup

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.PartNodupRow

variable [X86WP.XHost]

theorem cross_rest_rec (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (blk : List CInfoH) (p : BlockShape)
    {Q : List ProjTableH} {c0 c1 : RState} {isRec : Bool} {t t' u u' : RState}
    {F R : List CInfoH}
    (hq : @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1))
    (hFrun : @blockFormers RState T.I p isRec t = .ok (F, t'))
    (hRrun : @blockRecsF2 RState T.I p p.recs u = .ok (R, u')) :
    (∀ a ∈ F, ∀ b ∈ R, a.cv.name ≠ b.cv.name) ∧
      (∀ a ∈ blockCtors p, ∀ b ∈ R, a.cv.name ≠ b.cv.name) := by
  obtain ⟨s0, ms, s0', hred, isRec₂, s1, q, s2, hpass, hrm⟩ :=
    ConLecheX86.F2.Prove.F11.Drv.MissRecsGrown.missGrown_recs T hccv hkf mode fe blk p c0 Q c1 hq
  have hnames : R.map (·.cv.name) = p.recs.map (·.cvR.name) :=
    @ConLecheX86.F2.Prove.F11.Blk.NodupCross.blockRecs_names RState T.I p p.recs u u' R hRrun
  have hbn : ∀ b ∈ R, b.cv.name ∈ p.recs.map (·.cvR.name) := by
    intro b hb
    rw [← hnames]
    exact List.mem_map.2 ⟨b, hb, rfl⟩
  obtain ⟨ta, tb, hcons⟩ := @ConLecheX86.F2.Prove.F11.Blk.NodupCross.checkBlockPass_cons RState T.I
    mode fe { p with members := ms } isRec₂ s1 s2 q hpass
  have hrel : ConLecheX86.Prove.F11.Drv.CheckBlock.RMRel p.members ms :=
    @ConLecheX86.F2.Prove.F11.Drv.CheckBlock.reduceMembers_post RState T.I mode fe p.nP p.members s0 ms s0' hred
  have hdecl : ms.map (·.declared) = p.members.map (·.declared) :=
    ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33.rmrel_declared hrel
  have hac : q.p.allCtors = p.allCtors :=
    @ConLecheX86.F2.Prove.F11.Drv.RecsTailTie.pass_allCtors RState T.I mode fe p ms
      isRec₂ q s0 s0' s1 s2 hred hpass
  constructor
  · intro a ha b hb
    have hmiss := ConLecheX86.Prove.F11.Blk.NodupCross.consBlockCtors_miss q.p.nP q.p.ctorGroups q.env1
      c0.store b.cv.name (hrm b.cv.name (hbn b hb))
    have hfold := @ConLecheX86.Prove.F11.Blk.NodupCross.consBlockInds_miss RState T.I q.p isRec₂
      (ms.map (·.declared)) 0 fe q.env1 ta tb hcons c0.store b.cv.name hmiss.1
    have hmem : a.cv ∈ ms.map (·.declared) := by
      rw [hdecl]
      exact @ConLecheX86.Prove.F11.Drv.BlockConstNames.blockFormers_cv RState T.I p isRec t t' F hFrun a ha
    exact hfold.2 a.cv hmem
  · intro a ha b hb
    have hmiss := ConLecheX86.Prove.F11.Blk.NodupCross.consBlockCtors_miss q.p.nP q.p.ctorGroups q.env1
      c0.store b.cv.name (hrm b.cv.name (hbn b hb))
    have hall : ∀ c ∈ q.p.allCtors, c.1.name ≠ b.cv.name :=
      ConLecheX86.Prove.F11.Drv.RecsTailTie.allCtors_of_ctorGroups hmiss.2
    rw [hac] at hall
    obtain ⟨cc, hcc, he⟩ := List.mem_map.mp (ConLecheX86.Prove.F11.Drv.BlockConstNames.blockCtors_cv a ha)
    rw [← he]
    exact hall cc hcc

theorem nodup_row (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) :
    ConLecheX86.F2.Prove.F11.Drv.PartFresh.NodupRow T := by
  intro mode fe blk p Q cs c0 c1 c2 hdn hq hbc
  obtain ⟨isRec, F, R, t₁, t₂, t₃, _hir, hFrun, hRrun, rfl⟩ :=
    @ConLecheX86.F2.Prove.F11.Blk.NodupCross.blockConstants_split RState T.I p c1 c2 cs hbc
  obtain ⟨hFR, hCR⟩ := cross_rest_rec T hccv hkf mode fe blk p hq hFrun hRrun
  exact ConLecheX86.Prove.F11.Blk.NodupCross.nodup_three
    (@ConLecheX86.F2.Prove.F11.Blk.StepFreshNames.hF_of_checkBlockQ RState T.I _ mode fe blk p Q c0 c1 isRec
      t₁ t₂ F hq hFrun hdn ConLecheX86.Prove.F11.Drv.PartNameNodup.bridge)
    (@ConLecheX86.F2.Prove.F11.Blk.StepFreshNames.hC_of_checkBlockQ RState T.I _ mode fe blk p Q c0 c1
      hq ConLecheX86.Prove.F11.Drv.PartNameNodup.bridge)
    (@ConLecheX86.F2.Prove.F11.Blk.NodupCross.recs_nodup RState T.I mode fe blk p Q c0 c1 t₂ t₃ R
      ConLecheX86.Prove.F11.Drv.PartNameNodup.bridge hq hRrun)
    (ConLecheX86.F2.Prove.F11.Blk.CrossFormerCtor.cross_former_ctor T hccv hkf mode fe blk p hq hFrun)
    hFR hCR

end ConLecheX86.F2.Prove.F11.Blk.PartNodupRow
