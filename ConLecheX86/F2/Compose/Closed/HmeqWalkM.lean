import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Closed.HmeqWalk
import ConLecheX86.F2.Prove.F11.CcvEight158
import ConLecheX86.F2.Compose.Bridge.PinViewWholeM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed.HmeqWalkM

open ConLeche ConLecheX86.Model ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

/-- **The resolve equation at one state** `s`, at the map's tier `TierM.theTierM M L`: the fast resolve check and
the arms' `resolveAt` run to the same result at `s`, under `WF2`, `EnvOKV`, the R bits at a boundary view, `WkOK`
and a live handle. -/
theorem hwalk_theTierM [X86WP.XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (e : Handle) (s : RState) (env : Env), s.store.WF2 → EnvOKV s.store fe env →
      (fe.ovl = [] → ConLecheX86.Link.ResOK env s.store) → WkOK s.store fe.wk →
      ConLecheX86.Prove.F7.LiveE s.store e →
      ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR (ConLecheX86.F2.Compose.TierM.theTierMR M L) fe e s
        = ConLecheX86.Model.Arms.resolveAtR
            (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
            (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe e s := by
  intro fe e s env h1 h2 h3 h4 h5
  have h := ConLecheX86.F2.Compose.Closed.HmeqWalk.hwalk_theTier L fe e s env h1 h2 h3 h4 h5
  unfold ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR at h ⊢
  rw [ConLecheX86.F2.Compose.TierM.theTierM_IR M L]
  exact h

/-- **The discharge of `CcvRes` at `theTierM M L`, from `KRep`'s own parts**: `WF2` is `StoreImgOK2.wf2`; `EnvOKV`
at the current view is the map twin `PinViewWholeM.okv_of_krepM'`; `WkOK` is its field `wk`; at `fe.ovl = []` the
kept part's `KeptMore.res : RBase σ.store fe` gives an `env'` with `EnvOKV` at the base view, which IS `fe` there
(`CrHrun.envOKV_of_base`), so `env' = env` (`envOKV_unique`) and its `Store.ResOK` is the law's. -/
theorem ccvRes_theTierM [X86WP.XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Closed.HmeqWalk.CcvRes (ConLecheX86.F2.Compose.TierM.theTierMR M L) := by
  intro fe x σ hk
  have hk' : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ := hk
  obtain ⟨env, hokv⟩ := ConLecheX86.F2.Compose.Bridge.PinViewWholeM.okv_of_krepM' M L hk'
  refine ⟨hk'.1.wf2, hokv.wk, env, hokv, ?_⟩
  intro ho
  obtain ⟨env', hv', hr', -, -⟩ := hk'.2.2.2.2.2.res
  have hb : EnvOKV σ.store fe env' := ConLecheX86.F2.Prove.F9.CrHrun.envOKV_of_base ho hv'
  obtain rfl := ConLecheX86.F2.Compose.Closed.HmeqWalk.envOKV_unique hokv hb
  exact hr'

/-- **The walk equation at a represented state**: from the law, at a state the tier's view represents and a live
handle, the two runs agree at that state. -/
theorem hwalk_of_ccvResM [X86WP.XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hR : ConLecheX86.F2.Compose.Closed.HmeqWalk.CcvRes (ConLecheX86.F2.Compose.TierM.theTierMR M L))
    {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Compose.TierM.theTierMR M L).V} {s : RState}
    {e : Handle}
    (hk : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.theTierMR M L).V fe x s)
    (hlive : ConLecheX86.Prove.F7.LiveE s.store e) :
    ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR (ConLecheX86.F2.Compose.TierM.theTierMR M L) fe e s
      = ConLecheX86.Model.Arms.resolveAtR
          (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
          (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe e s := by
  obtain ⟨hwf, hwk, env, henv, hres⟩ := hR fe x s hk
  exact hwalk_theTierM M L fe e s env hwf henv
    (fun ho => ConLecheX86.F2.Prove.F9.CrHrun.resOK_of_storeResOK (hres ho)) hwk hlive

/-- `hwalk_of_ccvResM` with the law discharged: no premise beyond the represented state and the live handle. -/
theorem hwalk_krepM [X86WP.XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Compose.TierM.theTierMR M L).V} {s : RState}
    {e : Handle}
    (hk : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.theTierMR M L).V fe x s)
    (hlive : ConLecheX86.Prove.F7.LiveE s.store e) :
    ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR (ConLecheX86.F2.Compose.TierM.theTierMR M L) fe e s
      = ConLecheX86.Model.Arms.resolveAtR
          (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
          (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe e s :=
  hwalk_of_ccvResM M L (ccvRes_theTierM M L) hk hlive

theorem hmeqAtM [X86WP.XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Compose.TierM.theTierMR M L).V) (s : RState)
      (e : Handle),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.theTierMR M L).V fe x s →
      (s.store.decodeE e).isSome →
      ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR (ConLecheX86.F2.Compose.TierM.theTierMR M L) fe e s
        = ConLecheX86.Model.Arms.resolveAtR
            (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
            (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe e s :=
  fun _ _ _ _ hk hd => hwalk_krepM M L hk (ConLecheX86.Prove.F11.liveE_of_decodeE hd)

end ConLecheX86.F2.Compose.Closed.HmeqWalkM

/-! Axiom prints, guarded by full name. -/
