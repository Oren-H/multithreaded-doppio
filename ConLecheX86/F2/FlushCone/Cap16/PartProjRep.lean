import ConLecheX86.F2.FlushCone.Cap16.TopIndArgs
import ConLecheX86.FlushCone.Cap16.TopIndArgs
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame

variable [X86WP.XHost]

def ProjRep (V : Tables2) : Prop :=
  ∀ (x : PromoArgs2 V) (gh : Ghost V) (k0 : Nat) (v : CValH) (caps : IndCapsH)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tab' : ProjTab),
    x.st.WF → EnvAtBoundary2 x → AtCtors x gh →
    x.fe.base.consts[k0]? = some (.indInfo v caps) → x.e.off[k0]? = some gh.i →
    offTab gh ≠ 0 → ProjPost x gh (offTab gh) st' img' vi' tab' →
    CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps) = CInfoH.mapH gh.rho (.indInfo v caps) →
    EnvRep st' ⟨(afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V, [], x.fe.wk⟩ img'
        (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').e ∧
      TailsIn (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').e.ews gh.i
        (CInfoH.mapH gh.rho (.indInfo v caps))

end ConLecheX86.F2.Prove.Cap16.TopInd
