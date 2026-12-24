import ConLecheX86.Compose.Supply.InitAtEntry
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F7.Knot

open Kraken.X64

namespace ConLecheX86.F2.Link
open ConLeche ConLecheX86.Model
open ConLecheX86.Link (KOKL KOKB InitOK kokL_initX)

variable {P env : Env} {fe : EnvV}

theorem kokL_initAt (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {st : Store} {inLen : Nat} (hctx : st.ctx = []) (hwf : st.WF)
    (hbase : EnvOK st fe.base P) (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P)
    (hT' : ViewEnv P env) (hE : ConLecheX86.Link.Kept.EnvExtT P env) : KOKL P env fe (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inLen).up :=
  kokL_initX hctx hwf hbase hview hres hT hT' (fun _ h => List.eq_of_mem_replicate h) hE

theorem kokB_initAt (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {st : Store} {inLen : Nat} (hctx : st.ctx = []) (hwf : st.WF)
    (hbase : EnvOK st fe.base P) (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P)
    (hT' : ViewEnv P env) (hE : ConLecheX86.Link.Kept.EnvExtT P env) : KOKB false P env fe (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inLen) :=
  ⟨rfl, hctx, kokL_initAt M hctx hwf hbase hview hres hT hT' hE⟩

theorem initAt_initOKL (L2 : Lim2) (mkB : EnvV → Bodies) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    InitOK (knotCoreF2 L2 mkB) (KOKB false) (fun n st => ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st n) :=
  fun {_} {_} {_} hctx hwf hok hV hres => kokB_initAt M hctx hwf hok hV hres HeadEnv.empty HeadEnv.empty.view (ConLecheX86.Link.Kept.envExt_refl ConLecheX86.Link.Kept.Facts.empty.storedT)

theorem initAt_store_eq (L2 : Lim2) (mkB : EnvV → Bodies) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    ∀ n st, (knotCoreF2 L2 mkB).store (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st n) = st :=
  fun _ _ => rfl

end ConLecheX86.F2.Link
