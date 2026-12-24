import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.Kept

variable [XHost]

/-- **A `KeptKRel` and a `KeptLbv` over it give an `LbvView`**. The X-map's, the PAIR's, T15's and the side
tables T1M / T2M's cells are folded into the rest, and what is left beside them is LBV's table. -/
def lbvViewOf {L2 : Lim2} (V : ConLecheX86.F2.Prove.F7.KView) (K : KeptKRel L2 V) (L : KeptLbv L2 V K) :
    ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView V where
  lbvI := L.lbvI
  krest := fun S B k =>
    ConLecheX86.Prove.Kept.XCells S (K.xi k) ∗ ConLecheX86.Prove.Kept.PairCells S (K.pi k) ∗
      ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi k) ∗
      ConLecheX86.Prove.Kept.LGCells S (K.li k) ∗ ConLecheX86.Prove.Store.T1MCells S (K.t1m k) ∗
      ConLecheX86.Prove.Store.T2MCells S (K.t2m k) ∗ L.krest S B k
  cells := by
    intro S B k
    rw [K.cells S B k, L.cells S B k]
    simp only [sepConj_assoc]
    ac_nf
  ok := L.ok
  acc := L.acc
  back := by
    intro fe img k σ ws hk hlen hok
    obtain ⟨k', hk', hgk, hxi, hpi, hhi, hli, ht1, ht2, hlbv, hkr⟩ := L.back ws hk hlen hok
    exact ⟨k', hk', hgk, hlbv, fun S B => by rw [hxi, hpi, hhi, hli, ht1, ht2, hkr]⟩

end ConLecheX86.F2.Compose.Bridge.Kept
