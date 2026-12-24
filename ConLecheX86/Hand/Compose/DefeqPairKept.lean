import ConLecheX86.Hand.Prove.F7.DefeqPair
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.Prove.Kept.ModelPair

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Hand.Prove.F7.DefeqPair
open ConLecheX86.F2.Prove.Kept.PairHome (HCells)

namespace ConLecheX86.Hand.Compose.DefeqPairKept

/-- The answer's code of its decoding, for an answer of 0, 1 or 2. -/
theorem pgCode_bdec {v : Nat} (h : v ≤ 2) : ConLecheX86.F2.Prove.F7.DefeqC.pgCode (bdec v) = v := by
  match v, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-- **The images of the pairs' table in a knot view with a kept-table relation.** -/
def imgsOfKept (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) : PairImgs V where
  pi := K.pi
  hi := K.hi
  sec := RState.second
  rest S B k := XCells S (K.xi k) ∗ LGCells S (K.li k) ∗ T1MCells S (K.t1m k) ∗ T2MCells S (K.t2m k) ∗ K.rest S B k
  cells S B k := by
    rw [K.cells]
    generalize XCells S (K.xi k) = a
    generalize PairCells S (K.pi k) = b
    generalize HCells S (K.hi k) = c
    ac_rfl
  acc h := ⟨⟨h.1.1, (K.acc h.2.2.2.2).2.2.2.1⟩, (K.acc h.2.2.2.2).2.2.1⟩

/-- **The pairs' table of a knot view with a kept-table relation.** -/
def pairOfKept (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) : PairKView V where
  toPairImgs := imgsOfKept K
  ok h := (K.krel h.2.2.2.2).pair.ok
  get h e a b hla hlb := by
    obtain ⟨hane, ha3, hcap, -, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts h.1 hla
    obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts h.1 hlb
    have hp := (K.krel h.2.2.2.2).pair
    have hval := hp.get (Nat.pos_of_ne_zero hane) (by omega) hb32 e
    rw [show ConLecheX86.F2.Prove.F7.DefeqC.last _ e a b = _ from hval.symm]
    exact (pgCode_bdec (hp.get_le (Nat.pos_of_ne_zero hane) (by omega) hb32 e)).symm

end ConLecheX86.Hand.Compose.DefeqPairKept
