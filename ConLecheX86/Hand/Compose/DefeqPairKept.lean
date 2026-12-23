import ConLecheX86.Hand.Prove.F7.DefeqPair
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Prove.F7.Infer.Entry

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Hand.Prove.F7.DefeqPair

namespace ConLecheX86.Hand.Compose.DefeqPairKept

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-- **The PAIR's structure of a knot view with a kept-table relation.** -/
def pairOfKept (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) : PairKView V where
  pi := K.pi
  rest S B k := XCells S (K.xi k) ∗ LGCells S (K.li k) ∗ T1MCells S (K.t1m k) ∗ T2MCells S (K.t2m k) ∗
    K.rest S B k
  cells S B k := by
    rw [K.cells]
    exact sepConj_left_comm _ _ _
  ok h := (K.krel h.2.2.2.2).pair.ok
  acc h := RdOK.of_wr (K.acc h.2.2.2.2).2.2.1
  get h e a b hla hlb := by
    obtain ⟨hane, -, -, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts h.1 hla
    obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts h.1 hlb
    have hkr := K.krel h.2.2.2.2
    have hval := hkr.pair.get (by omega) ha32 hb32 e
    rw [← hval, ConLecheX86.F2.Compose.F7Edges10.pgCode_bdec
      (ConLecheX86.Compose.F7Edges10.pair_get_le_two hkr.pair (by omega) ha32 hb32 e)]

end ConLecheX86.Hand.Compose.DefeqPairKept
