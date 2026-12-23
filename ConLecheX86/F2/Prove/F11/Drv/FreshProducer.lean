import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Prove.F11.Blk.PartFreshNames

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Drv.PartFresh

/-- **Row 5, the `undecl` field**: every installed constant's name has `declOf = 0`
at the answer state of `blockConstants`. -/
abbrev UndeclRow (T : ConLecheX86.F2.Prove.F11.TierI) : Prop :=
  ∀ {mode : ConLeche.CheckMode} {fe : EnvV} {img : StoreImg2} {en : ConLecheX86.Prove.Env.EnvImg}
    {blk : List CInfoH} {p : BlockShape} {Q : List ProjTableH} {cs : List CInfoH}
    {c0 c1 c2 : RState},
    ConLecheX86.F2.Prove.F7.EnvOKW fe c0.store img en →
    (∀ ms ∈ p.members, ms.declared.name = ms.cvT.name) →
    @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1) →
    @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p c1 = .ok (cs, c2) →
    ∀ c ∈ cs, c2.store.declOf c.cv.name = 0

/-- **Row 6, the `nodup` field**: the installed names are pairwise distinct. -/
abbrev NodupRow (T : ConLecheX86.F2.Prove.F11.TierI) : Prop :=
  ∀ {mode : ConLeche.CheckMode} {fe : EnvV} {blk : List CInfoH} {p : BlockShape}
    {Q : List ProjTableH} {cs : List CInfoH} {c0 c1 c2 : RState},
    (∀ ms ∈ p.members, ms.declared.name = ms.cvT.name) →
    @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1) →
    @ConLecheX86.Model.Ind.blockConstantsF2 RState T.I p c1 = .ok (cs, c2) →
    (cs.map (·.cv.name)).Nodup

theorem fresh_of_rows (T : ConLecheX86.F2.Prove.F11.TierI) (hu : UndeclRow T) (hn : NodupRow T) :
    ConLecheX86.F2.Prove.F11.Drv.FreshPremise T := by
  intro mode fe img en blk p Q cs c0 c1 c2 hrep hdn hlive h3 h4
  exact
    { names := ConLecheX86.Prove.F11.Blk.PartFreshNames.names_of_csLive hlive
      nodup := hn hdn h3 h4
      undecl := hu hrep hdn h3 h4 }

end ConLecheX86.F2.Prove.F11.Drv.PartFresh
