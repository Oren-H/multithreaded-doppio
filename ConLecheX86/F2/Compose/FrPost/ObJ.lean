import ConLecheX86.Compose.Bridge.FrPreJ
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.FrPreJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Layout
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap areas fixedAreas)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.F2.Compose.Bridge.FrPreJ (orderGhostJ)

namespace ConLecheX86.F2.Compose.FrPost.ObJ
open_if_ns ConLecheX86.Compose.FrPost.ObJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

omit [XHost] in
/-- ORDER's area is one of the map's regions. -/
theorem order_mem_areas (M : LMap) : ((M.order, 4 * M.cDecl) : Nat × Nat) ∈ areas M := by
  simp [areas, fixedAreas]

/-- **ORDER's read access at the junction, over the map** (hq lemma 4). The first `4 * |ord|` bytes
at `orderGhostJ M (Wof a)`'s base are readable, whenever the list fits ORDER's `M.cDecl` cells. -/
theorem obJ {a : CallArgs} (M : LMap) {ord : List (BitVec 32)}
    (hb : BootOK a) (hw : WrOK a.work a.wlen) (hOK : M.OK (Lof a))
    (hord : ord.length ≤ M.cDecl) :
    RdOK (orderGhostJ M (Wof a)).ob (4 * ord.length) := by
  have hin := hOK.inside _ (order_mem_areas M)
  have hendB := hOK.endB_le
  have hle : M.order + 4 * ord.length ≤ Lof a := by
    simp only at hin
    omega
  show RdOK (Wof a + BitVec.ofNat 64 M.order) (4 * ord.length)
  exact RdOK.of_wr (ConLecheX86.Compose.Values.PartFrAcc.work_wr hb hw hle)

end ConLecheX86.F2.Compose.FrPost.ObJ
