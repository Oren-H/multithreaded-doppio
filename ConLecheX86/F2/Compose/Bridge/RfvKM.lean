import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Compose.Bridge.RfvKM

variable [XHost]

omit [XHost] in
/-- **The kept tables' cells over the map are the walk words and a rest** that does not depend on the walk's
generation or area. The map form of `RfvK.kept_split`, from `WholeM.keptCellsW_split`. -/
theorem kept_splitM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64)
    (k : ConLecheX86.F2.Prove.View.KeptW) :
    ∃ R : SepProp, ∀ g ws,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k g ws) =
        (R ∗ ConLecheX86.F2.Compose.Bridge.RfvK.walkW S (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k g ws)) :=
  ⟨ConLecheX86.F2.Prove.View.WholeM.keptRestW M S k,
   fun g ws => ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M S B
     (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k g ws)⟩

omit [XHost] in
/-- The kept invariants over the map survive a new walk generation and area. The map form of
`RfvK.keptOK_walk`; `KeptMore M`'s `limbLen` reads `lsp`, which `keptOf` does not touch. -/
theorem keptOK_walkM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2}
    {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ)
    {g : BitVec 32} {ws : List (BitVec 64)} (hl : ws.length = aWords) (hs : StampsLe g ws) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img
      (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k g ws) σ :=
  ⟨⟨h.1.krel, h.1.t89, h.1.t11, h.1.side, h.1.leqvVals, h.1.inst, hl, hs, h.1.lrel, h.1.lbound,
    h.1.lbvLen, h.1.lbvFit, h.1.lbvOK, h.1.geom⟩, { h.2 with }⟩

omit [XHost] in
/-- The walk area's length over the map. The map form of `RfvK.kept_walkLen`. -/
theorem kept_walkLenM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2}
    {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : k.walk.length = aWords :=
  h.1.walkLen

omit [XHost] in
/-- The walk's stamps over the map. The map form of `RfvK.kept_stamps`. -/
theorem kept_stampsM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2}
    {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : StampsLe k.gen k.walk :=
  h.1.stamps

end ConLecheX86.F2.Compose.Bridge.RfvKM
