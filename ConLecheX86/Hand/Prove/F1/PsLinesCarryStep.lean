import ConLecheX86.Hand.Prove.F1.PsLinesPred627

open X86WP.Heap

namespace ConLecheX86.Hand.Prove.F1.PsLinesCarryStep

open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digits8)
open ConLecheX86.Hand.Prove.F1.PsLinesCarry (carryW)
open ConLecheX86.Hand.Prove.F1.PsLinesPred627 (Pred PredW CarryIn Pred.pos PredW.carryIn CarryIn.miss
  CarryIn.carry PredW.pred)

/-- The word the carry block leaves in `r13`, from `r13 = r`, as its steps give it. -/
abbrev stepW (r : BitVec 64) : BitVec 64 :=
  r - 4123389851770370361#64 -
      ((9259542123273814144#64 &&& (r - 4123389851770370361#64)) >>> 7) * 246#64 +
    3472328296227680304#64

/-- The steps' word is `carryW`. -/
theorem stepW_eq (r : BitVec 64) : stepW r = carryW r := by
  have ha : r + 1#64 + 0xC6C6C6C6C6C6C6C6#64 = r - 4123389851770370361#64 := by bv_omega
  show _ = (r + 1#64 + 0xC6C6C6C6C6C6C6C6#64) -
      (((r + 1#64 + 0xC6C6C6C6C6C6C6C6#64) &&& 0x8080808080808080#64) >>> 7) * 246#64 + 0x3030303030303030#64
  rw [ha, BitVec.and_comm]

/-- The carry block after a hit (`r12` one up), `r13` not the word of `99999999`: the prediction of `w + 1`. -/
theorem Pred.carryHit {r12 r13 : BitVec 64} (h : Pred r12 r13) (hm : r12.msb = false)
    (ht : (r13 == 4123389851770370361#64) = false) : Pred (r12 + 1#64) (stepW r13) := by
  rw [stepW_eq]
  refine PredW.pred (CarryIn.carry (PredW.carryIn (Pred.pos h hm)) ?_)
  intro e
  rw [e] at ht
  exact absurd ht (by decide)

/-- The carry block after a number `v` of eight digits read at the bytes `bs` (`r12 = v + 1`), the word not that
of `99999999`: the prediction of `v + 1`. -/
theorem Pred.carryMiss {v : Nat} (h1 : 10 ^ 7 ≤ v) (h2 : v < 10 ^ 8) {bs : List (BitVec 8)}
    (hb : bytesU bs = digits8 v)
    (ht : (X86WP.bswap64 (wordOfBytes .W64 bs) == 4123389851770370361#64) = false) :
    Pred (BitVec.ofNat 64 v + 1#64) (stepW (X86WP.bswap64 (wordOfBytes .W64 bs))) := by
  rw [stepW_eq]
  refine PredW.pred (CarryIn.carry (CarryIn.miss h1 h2 hb) ?_)
  intro e
  rw [e] at ht
  exact absurd ht (by decide)

end ConLecheX86.Hand.Prove.F1.PsLinesCarryStep
