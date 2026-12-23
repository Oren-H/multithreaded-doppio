import ConLecheX86.F2.Prove.F11.Drv.FreshProducer
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Prove.F11.Drv.MissRecs
import ConLecheX86.Prove.F11.Drv.UndeclAssembly

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Drv.Undecl

variable [X86WP.XHost]

/-- **Steps 1-4 with each group's miss as a hypothesis**. -/
theorem undecl_of_misses
    (ib_install_model_declKeep : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {p : BlockShape} {s s' : RState}
      {cs : List CInfoH},
      @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p s = .ok (cs, s') →
        s'.store.decl = s.store.decl ∧ s'.store.natRes = s.store.natRes ∧ s'.store.strRes = s.store.strRes)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T)
    {mode : ConLeche.CheckMode} {fe : EnvV} {img : StoreImg2} {en : ConLecheX86.Prove.Env.EnvImg}
    {blk : List CInfoH} {p : BlockShape} {Q : List ProjTableH} {cs : List CInfoH} {c0 c1 c2 : RState}
    (hrep : ConLecheX86.F2.Prove.F7.EnvOKW fe c0.store img en)
    (hdn : ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name)
    (h3 : @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1))
    (h4 : @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p c1 = .ok (cs, c2))
    (hF : ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.members.map (·.cvT.name))
      (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p))
    (hC : ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.allCtors.map (·.1.name))
      (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p))
    (hR : ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.recs.map (·.cvR.name))
      (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p))
    (hgrp : ∀ c ∈ cs, c.cv.name ∈
      p.members.map (·.declared.name) ++ p.allCtors.map (·.1.name) ++ p.recs.map (·.cvR.name)) :
    ∀ c ∈ cs, c2.store.declOf c.cv.name = 0 := by
  intro c hc
  have hmiss : (fe.findV c0.store c.cv.name).isSome = false := by
    rcases List.mem_append.mp (hgrp c hc) with h12 | hr
    · rcases List.mem_append.mp h12 with hf | hct
      · obtain ⟨ms, hms, hn⟩ := List.mem_map.mp hf
        refine hF c0 Q c1 h3 c.cv.name ?_
        rw [← hn, hdn ms hms]
        exact List.mem_map.mpr ⟨ms, hms, rfl⟩
      · exact hC c0 Q c1 h3 c.cv.name hct
    · exact hR c0 Q c1 h3 c.cv.name hr
  have h0 : c0.store.declOf c.cv.name = 0 :=
    ConLecheX86.F2.Prove.F11.Drv.declOf_zero_of_declared_rep hrep.rep
      (ConLecheX86.Prove.F11.Drv.Undecl.declared_false_of_findV hmiss)
  have hd3 : c1.store.decl = c0.store.decl :=
    congrArg Prod.fst
      (ConLecheX86.F2.Prove.F11.Drv.DeclKeepCBFree.dk_checkBlockQ_closed T hkf mode fe blk p c0 Q c1 h3)
  have hd4 : c2.store.decl = c1.store.decl :=
    (ib_install_model_declKeep T h4).1
  have hw : c2.store.declOf c.cv.name = c0.store.declOf c.cv.name := by
    unfold Store.declOf
    rw [hd4, hd3]
  rw [hw, h0]

theorem undecl_of_blockChecks
    (ib_install_model_declKeep : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {p : BlockShape} {s s' : RState}
      {cs : List CInfoH},
      @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p s = .ok (cs, s') →
        s'.store.decl = s.store.decl ∧ s'.store.natRes = s.store.natRes ∧ s'.store.strRes = s.store.strRes)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T)
    (hCtors : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (blk : List CInfoH) (p : BlockShape),
      ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.allCtors.map (·.1.name))
        (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p))
    (hRecs : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (blk : List CInfoH) (p : BlockShape),
      ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.recs.map (·.cvR.name))
        (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p))
    {mode : ConLeche.CheckMode} {fe : EnvV} {img : StoreImg2} {en : ConLecheX86.Prove.Env.EnvImg}
    {blk : List CInfoH} {p : BlockShape} {Q : List ProjTableH} {cs : List CInfoH} {c0 c1 c2 : RState}
    (hrep : ConLecheX86.F2.Prove.F7.EnvOKW fe c0.store img en)
    (hdn : ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name)
    (h3 : @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1))
    (h4 : @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p c1 = .ok (cs, c2)) :
    ∀ c ∈ cs, c2.store.declOf c.cv.name = 0 :=
  undecl_of_misses ib_install_model_declKeep
    T hkf hrep hdn h3 h4
    (ConLecheX86.F2.Prove.F11.Drv.missIn_checkBlockQ T hccv mode fe blk p hkf)
    (hCtors mode fe blk p) (hRecs mode fe blk p)
    (@ConLecheX86.Prove.F11.Drv.BlockConstNames.blockConstants_namesF2 RState T.I _ _ _ _ h4)

theorem undecl_row
    (ib_install_model_declKeep : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {p : BlockShape} {s s' : RState}
      {cs : List CInfoH},
      @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p s = .ok (cs, s') →
        s'.store.decl = s.store.decl ∧ s'.store.natRes = s.store.natRes ∧ s'.store.strRes = s.store.strRes)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) :
    ∀ {mode : ConLeche.CheckMode} {fe : EnvV} {img : StoreImg2} {en : ConLecheX86.Prove.Env.EnvImg}
      {blk : List CInfoH} {p : BlockShape} {Q : List ProjTableH} {cs : List CInfoH}
      {c0 c1 c2 : RState},
      ConLecheX86.F2.Prove.F7.EnvOKW fe c0.store img en →
      (∀ ms ∈ p.members, ms.declared.name = ms.cvT.name) →
      @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1) →
      @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p c1 = .ok (cs, c2) →
      ∀ c ∈ cs, c2.store.declOf c.cv.name = 0 :=
  fun hrep hdn h3 h4 =>
    undecl_of_blockChecks ib_install_model_declKeep T hccv hkf
      (fun mode fe blk p => ConLecheX86.F2.Prove.F11.Drv.FreshCtors33.missIn_ctors T hccv hkf mode fe blk p)
      (fun mode fe blk p => ConLecheX86.F2.Prove.F11.Drv.MissRecs.missIn_recs T hccv hkf mode fe blk p)
      hrep hdn h3 h4

end ConLecheX86.F2.Prove.F11.Drv.Undecl
