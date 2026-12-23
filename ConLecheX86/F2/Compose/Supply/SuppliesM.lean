import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Prove.View.HFacts
import ConLecheX86.Prove.View.HFacts

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.SuppliesM

variable [XHost] {L2 : Lim2}

theorem hH_supplyM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L))
      (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) fe x σ →
      ConLecheX86.F2.Prove.F7.Infer.InferH fe σ.store x.hs := by
  intro fe x σ h
  have hh : ConLecheX86.Prove.View.HOKW fe σ.store x.hs := h.2.2.2.1
  exact ConLecheX86.F2.Prove.View.inferH_of_slots h.1.wf hh.wk hh.bi

/-- **`AllF7i.hL` at the map's knot view**: the H area has the infer side's 83 slots, the pinned view giving all
4096. -/
theorem hL_supplyM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L))
      (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) fe x σ →
      83 ≤ x.hs.length := by
  intro fe x σ h
  have hh : ConLecheX86.Prove.View.HOKW fe σ.store x.hs := h.2.2.2.1
  exact ConLecheX86.Prove.View.hsLen_of_pins hh.bi

theorem hmax_supplyM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (img : ConLecheX86.Prove.Store.StoreImg2) (kp : ConLecheX86.F2.Prove.View.KeptW)
      (σ : RState),
      (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L).keptOK fe img kp σ →
      σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault :=
  fun _ _ _ _ h => h.2.maxNat

end ConLecheX86.F2.Compose.Supply.SuppliesM
