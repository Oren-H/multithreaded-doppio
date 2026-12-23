import ConLecheX86.F2.Prove.F11.Drv.FreshCtorsGrown33
import ConLecheX86.Prove.F11.Blk.NodupCross
import ConLecheX86.Prove.F11.Drv.BlockConstNames

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.CrossFormerCtor

variable [X86WP.XHost]

theorem cross_former_ctor (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (blk : List CInfoH) (p : BlockShape)
    {Q : List ProjTableH} {s s' : RState} {isRec : Bool} {t t' : RState} {F : List CInfoH}
    (hq : @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p s = .ok (Q, s'))
    (hF : @blockFormers RState T.I p isRec t = .ok (F, t')) :
    ∀ a ∈ F, ∀ b ∈ blockCtors p, a.cv.name ≠ b.cv.name := by
  obtain ⟨fe₁, p₁, isRec₁, u, u', hcons, hmiss⟩ :=
    ConLecheX86.F2.Prove.F11.Drv.FreshCtorsGrown33.ctors_miss_grown T hccv hkf mode fe blk p s Q s' hq
  intro a ha b hb
  have hbn : b.cv.name ∈ p.allCtors.map (·.1.name) := by
    obtain ⟨cc, hcc, he⟩ := List.mem_map.mp (ConLecheX86.Prove.F11.Drv.BlockConstNames.blockCtors_cv b hb)
    exact List.mem_map.2 ⟨cc, hcc, by rw [he]⟩
  have hfold :=
    @ConLecheX86.Prove.F11.Blk.NodupCross.consBlockInds_miss RState T.I p₁ isRec₁
      (p.members.map (·.declared)) 0 fe fe₁
      u u' hcons s.store b.cv.name (hmiss _ hbn)
  exact hfold.2 a.cv
    (@ConLecheX86.Prove.F11.Drv.BlockConstNames.blockFormers_cv RState T.I p isRec t t' F hF a ha)

end ConLecheX86.F2.Prove.F11.Blk.CrossFormerCtor
