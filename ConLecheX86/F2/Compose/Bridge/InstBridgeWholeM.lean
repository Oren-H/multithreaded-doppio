import ConLecheX86.F2.Compose.Bridge.InstBridgeWhole
import ConLecheX86.F2.Compose.Bridge.InstWords123
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KeptTblInst
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.MkNatLitKM
import ConLecheX86.F2.Prove.F11.Blk.InstallForms

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Compose.Bridge.InstBridgeWholeM

variable [XHost]

omit [XHost] in
theorem keptMore_instAllM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {E E' : EnvT} {wk : Wk} {cs : List CInfoH}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} {lr : BitVec 64}
    (hk : ConLecheX86.F2.Prove.View.WholeM.KeptMore M (EnvV.ofT E wk) k σ) (hwf : σ.store.WF)
    (hb : ConLecheX86.Prove.View.LitBasisWk (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1
      (EnvV.ofT E' wk) lr)
    (hr : LitResOK (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1 lr)
    (hhi : lr.toNat % 2 ^ 8 < 8)
    (hres : ConLecheX86.Prove.View.RBase
      (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1 (EnvV.ofT E' wk))
    (hfr : ConLecheX86.Prove.Env.Block.Fresh σ.store cs) {Q : List ProjTableH}
    (hE' : E' = ConLecheX86.Prove.Env.Block.envAfter wk σ.store E cs Q) :
    ConLecheX86.F2.Prove.View.WholeM.KeptMore M (EnvV.ofT E' wk) { k with lr := lr }
      { σ with store := (ConLecheX86.Prove.Env.Block.instAll wk cs (σ.store, E)).1 } :=
  let hx := ConLecheX86.Compose.Bridge.InstBridgeWhole.ext_instAll wk cs σ.store E
  { live := ⟨fun e sl key v hg => ConLecheX86.Prove.F7.LiveE.ext hx (hk.live.1 e sl key v hg), hk.live.2.mono (fun _ _ h => h) hx⟩
    wfit := hk.wfit
    lsBack := fun u v h => by
      obtain ⟨lu, h1, h2⟩ := hk.lsBack u v h
      exact ⟨lu, ConLecheX86.Link.decodeL_ext hx h1, ConLecheX86.Link.decodeL_ext hx h2⟩
    liveT89 := fun h v hv => ConLecheX86.Prove.F7.LiveE.ext hx (hk.liveT89 h v hv)
    liveRB := fun key v hv => ConLecheX86.Prove.F7.LiveE.ext hx (hk.liveRB key v hv)
    maxNat := hk.maxNat
    limbLen := hk.limbLen
    bools := by
      obtain ⟨nil, h0, h1, h2⟩ := hk.bools
      exact ⟨nil, hx.node? h0, hx.node? h1, hx.node? h2⟩
    lit := ⟨hb, hr⟩
    res := hres
    lrHi := hhi
    llive := ConLecheX86.Prove.Kept.LocLive.of_loc hk.llive rfl hx
    mem := ConLecheX86.F2.Compose.Bridge.KeptTblInst.keptTblOK_envAfter hwf hfr hk.mem hE' }

def instBridgeWholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hPay : ConLecheX86.F2.Compose.Bridge.InstBridgeWhole.InstPayloadOK)
    (hKept : ConLecheX86.F2.Compose.Bridge.InstBridgeWhole.InstKeptOKW L2)
    (hLitB : ConLecheX86.F2.Compose.Bridge.InstBridgeWhole.InstKeptLitBasis) :
    ConLecheX86.F2.Prove.F11.Blk.InstBridge (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  lit := fun k => k.lr
  rest := fun S _B k => ConLecheX86.F2.Compose.Bridge.MkNatLitKM.keptNoLitWM M S k
  upd := fun k l => { k with lr := l }
  cells := fun S B k => ConLecheX86.F2.Compose.Bridge.MkNatLitKM.keptCellsW_litM M S B k
  rest_upd := fun _ _ _ _ => rfl
  lit_upd := fun _ _ => rfl
  geom_upd := fun k _ => (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl k
  lit_ok := fun _ _ _ _ hk =>
    ConLecheX86.Prove.View.litView_of_litResOK hk.2.lit.2 hk.2.lrHi
  h_wk := fun _ _ _ h => ConLecheX86.Compose.Bridge.InstBridgeWhole.h_wk_whole h
  inst := fun wk E cs Q σ img tv hs k ews offs lr e' hT hH hK _hN hnm hlt hwf hfr hL hQ hSI _hER hLV =>
    ⟨⟨ConLecheX86.Compose.Bridge.InstBridgeWhole.bvarOK_instAll hT.1,
        ConLecheX86.F2.Compose.Bridge.InstBridgeWhole.genOK_instAll hT.2.1,
        hPay wk E cs σ img ews offs hT.2.2 hnm hSI⟩,
      ConLecheX86.Compose.Bridge.InstBridgeWhole.hOKW_instAll hH,
      hKept wk E cs Q σ img k ews offs lr hK.1 hnm hSI,
      keptMore_instAllM hK.2 hwf.toWF
        (hLitB wk E cs Q σ _ lr (ConLecheX86.F2.Prove.View.WholeM.keptMore_toOld hK.2) hlt hLV)
        (ConLecheX86.Prove.View.litResOK_of_litView hLV)
        (ConLecheX86.Prove.View.litView_hi hLV)
        (ConLecheX86.Prove.View.RBase.instAll hwf.toWF hK.2.res hfr hL hQ) hfr rfl⟩

def instBridgeWholeM_closed (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F11.Blk.InstBridge (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  instBridgeWholeM M L ConLecheX86.F2.Compose.Bridge.InstWords123.instPayloadOK
    ConLecheX86.F2.Compose.Bridge.InstWords123.instKeptOKW ConLecheX86.F2.Compose.Bridge.InstWords123.instKeptLitBasis

end ConLecheX86.F2.Compose.Bridge.InstBridgeWholeM
