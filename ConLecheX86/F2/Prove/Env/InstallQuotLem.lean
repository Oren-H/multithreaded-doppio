import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Repair3
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Roots.R02Intern
import ConLecheX86.Prove.Env.InstallQuotLem

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot

/-- **A maker step keeps the ENV view**: an intern of a node
that is not a name, the image grown. -/
theorem envRep_intern {st st' : Store} {V : EnvV} {img img' : StoreImg2} {e : EnvImg} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (hi : st.intern2 v = some (h, st')) (hv : ∀ w, v ≠ .n w) (hg : Grow2 img img') :
    ConLecheX86.F2.Prove.Env.EnvRep st' V img' e :=
  ConLecheX86.F2.Prove.Env.EnvRep.of_step hok hr
    (ConLecheX86.F2.Prove.Env.InstallQuot.intern_ext hok.wf hi)
    (ConLecheX86.F2.Prove.Env.InstallQuot.intern_decl hi) hg
    (fun _ _ hg' hn => by rw [ConLecheX86.F2.Prove.Env.InstallQuot.intern_names hi hv hg'] at hn; cases hn)

def QuotCtorFact : Prop :=
  ∀ {st : Store} {img : StoreImg2} {wk : Wk} {cv : CValH}, StoreImgOK2 st img → WkOK st wk →
    quotPinHitH st .ctor cv = some true → quotAtHF2 st .ctor cv = some (.ctorInfo cv 2 1 (wk.get .quotName), st)

def QuotSoundFact : Prop :=
  ∀ {st : Store} {img : StoreImg2} {cv : CValH}, StoreImgOK2 st img →
    quotPinHitH st .sound cv = some true → quotAtHF2 st .sound cv = some (.axiomInfo cv, st)

def QuotTypeFact : Prop :=
  ∀ {st : Store} {img : StoreImg2} {cv : CValH}, StoreImgOK2 st img →
    quotPinHitH st .type cv = some true →
    quotAtHF2 st .type cv = some (.indInfo cv ConLecheX86.Prove.Env.QuotAt.quotCapsH, st)

def QuotRecFact : Prop :=
  ∀ {st : Store} {img : StoreImg2} {wk : Wk} {cv : CValH} {k : QuotKind}, StoreImgOK2 st img → WkOK st wk →
    (k = .lift ∨ k = .ind) → quotPinHitH st k cv = some true →
    ∀ {ds : List Handle}, ConLecheX86.Prove.Env.QuotAt.spineDoms st (ConLecheX86.Prove.Env.QuotAt.recN k) cv.type = some ds →
    ∀ {p0 : Handle}, cv.lps.head? = some p0 →
      quotAtHF2 st k cv =
        (ConLecheX86.F2.Prove.Env.QuotAt.quotRuleM st p0 (ConLecheX86.Prove.Env.QuotAt.recN k) ds).map
          (fun r => (ConLecheX86.Prove.Env.QuotAt.recCI k cv (wk.get .quotMkName) r.1 r.2.1, r.2.2))

end ConLecheX86.F2.Prove.Env.InstallQuot
