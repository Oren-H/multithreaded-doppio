import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.Bridge.DeclHDM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **The names' declaration words at every whole-view knot image, over the map `M`.** The `decls` field of
the view's environment part (`EnvOKW`, `KRep`'s third conjunct), which the map does not touch.

This is the hypothesis `hD` of the `st_mk_proj` and `st_mk_const` bridges at the small map. It asks no
placement, no field, no room and nothing of `M`. -/
theorem declWordOK_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        DeclWordOK2 σ.store x.img.us :=
  fun fe x σ h => (show ConLecheX86.F2.Prove.F7.EnvOKW fe σ.store x.img x.env from h.2.2.1).decls

end ConLecheX86.F2.Compose.Bridge.DeclHDM
