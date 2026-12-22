import ConLecheX86.Compose.Supply.InitAtEntry
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F7.Knot

namespace ConLecheX86.F2.Link
open ConLeche ConLecheX86.Model
open ConLecheX86.Link (KOK KOKL InitOK kok_initX kokL_initX)

variable {P env : Env} {fe : EnvV}

theorem kokL_initAt (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {st : Store} {inLen : Nat} (hwf : st.WF)
    (hbase : EnvOK st fe.base P) (hview : EnvOKV st fe env) (hres : st.ResOK P) :
    KOKL P env fe (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inLen) :=
  kokL_initX hwf hbase hview hres

/-- **The same at `KOKL`.** -/
theorem initAt_initOKL (L2 : Lim2) (mkB : EnvV → Bodies) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    InitOK (knotCoreF2 L2 mkB) KOKL (fun n st => ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st n) :=
  fun {_} {_} {_} hwf hok hV hres => kokL_initAt M hwf hok hV hres

theorem initAt_store_eq (L2 : Lim2) (mkB : EnvV → Bodies) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    ∀ n st, (knotCoreF2 L2 mkB).store (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st n) = st :=
  fun _ _ => rfl

end ConLecheX86.F2.Link
