import ConLecheX86.F2.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.Prove.F11.Blk.StepFreshNames

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.StepFreshNames

variable {σ : Type} [IndCtx σ]

theorem hF_of_checkBlockQ [X86WP.XHost] {mode : ConLeche.CheckMode} {fe : EnvV} {blk : List CInfoH} {p : BlockShape}
    {Q : List ProjTableH} {s s' : σ} {isRec : Bool} {t t' : σ} {L : List CInfoH}
    (hq : (ConLecheX86.F2.Prove.F11.Drv.checkBlockQ mode fe blk p : AM σ _) s = .ok (Q, s'))
    (hrun : (blockFormers p isRec : AM σ (List CInfoH)) t = .ok (L, t'))
    (hdn : ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name)
    (hb : ∀ l : List Handle, nameNodup l = true → l.Nodup) :
    (L.map (·.cv.name)).Nodup :=
  ConLecheX86.Prove.F11.Blk.StepFreshNames.formers_nodup hrun hdn
    (hb _ (ConLecheX86.F2.Prove.F11.Drv.checkBlockQ_nodup hq).2)

theorem hC_of_checkBlockQ [X86WP.XHost] {mode : ConLeche.CheckMode} {fe : EnvV} {blk : List CInfoH} {p : BlockShape}
    {Q : List ProjTableH} {s s' : σ}
    (hq : (ConLecheX86.F2.Prove.F11.Drv.checkBlockQ mode fe blk p : AM σ _) s = .ok (Q, s'))
    (hb : ∀ l : List Handle, nameNodup l = true → l.Nodup) :
    ((blockCtors p).map (·.cv.name)).Nodup :=
  ConLecheX86.Prove.F11.Blk.StepFreshNames.ctors_nodup p
    (hb _ (ConLecheX86.F2.Prove.F11.Drv.checkBlockQ_nodup hq).1)

end ConLecheX86.F2.Prove.F11.Blk.StepFreshNames
