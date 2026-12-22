import ConLecheX86.Hand.Prove.F1.PsLinesSite
import ConLecheX86.Hand.Prove.F1.PsLinesCarry

open X86WP.Heap

namespace ConLecheX86.Hand.Prove.F1.PsLinesPred627

open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digits8 enc8 enc8_low enc8_succ enc8_of_bytes bytes_of_enc8)
open ConLecheX86.Hand.Prove.F1.PsLinesCarry (carryW carryW_enc8_succ enc8_top)

/-- A prediction: `r12 = w`, eight digits, and `r13 = enc8 w`. -/
def PredW (r12 r13 : BitVec 64) : Prop :=
  ∃ w, 10 ^ 7 < w ∧ w < 10 ^ 8 ∧ r12 = BitVec.ofNat 64 w ∧ r13 = enc8 w

/-- The prediction registers: none (`r12` negative and `r13`'s low byte `0`) or a prediction. -/
def Pred (r12 r13 : BitVec 64) : Prop :=
  (r12.msb = true ∧ BitVec.setWidth 8 r13 = 48#8) ∨ PredW r12 r13

/-- No prediction. -/
theorem Pred.none {r12 r13 : BitVec 64} (h : r12.msb = true) (h0 : BitVec.setWidth 8 r13 = 48#8) :
    Pred r12 r13 :=
  Or.inl ⟨h, h0⟩

/-- No prediction as the entry and the blocks `ps_lines__t6i_<k>` set it: `r12 = -1`, `r13 = 0x30`. -/
theorem Pred.init : Pred 18446744073709551615#64 48#64 :=
  Pred.none (by decide) (by decide)

/-- The earlier invariant's prediction (last digit not `0`) is a prediction. -/
theorem PredW.of_old {r12 r13 : BitVec 64} (h : PsLinesPredict.PredW r12 r13) : PredW r12 r13 := by
  obtain ⟨w, h1, h2, _, h12, h13⟩ := h
  exact ⟨w, h1, h2, h12, h13⟩

/-- With `r12` not negative the registers hold a prediction. -/
theorem Pred.pos {r12 r13 : BitVec 64} (h : Pred r12 r13) (hm : r12.msb = false) : PredW r12 r13 := by
  rcases h with ⟨h1, _⟩ | h
  · rw [hm] at h1; cases h1
  · exact h

/-- With `r13`'s low byte not `0` the registers hold a prediction whose last digit is not `0`. -/
theorem Pred.fnW {r12 r13 : BitVec 64} (h : Pred r12 r13) (h0 : BitVec.setWidth 8 r13 ≠ 48#8) :
    PsLinesPredict.PredW r12 r13 := by
  rcases h with ⟨_, h48⟩ | ⟨w, h1, h2, h12, h13⟩
  · exact absurd h48 h0
  · refine ⟨w, h1, h2, ?_, h12, h13⟩
    intro hw
    apply h0
    rw [h13, enc8_low, hw]

/-- A hit at the function's place (`r13`'s low byte not `0`): the eight bytes whose swap equals `r13 - 1` are the
digits of `r12 - 1`. -/
theorem Pred.hitPrev {r12 r13 : BitVec 64} (h : Pred r12 r13) (h0 : BitVec.setWidth 8 r13 ≠ 48#8)
    {bs : List (BitVec 8)} (hb : bs.length = 8) (heq : X86WP.bswap64 (wordOfBytes .W64 bs) = r13 - 1#64) :
    ∃ w, 10 ^ 7 ≤ w ∧ w < 10 ^ 8 ∧ r12 - 1#64 = BitVec.ofNat 64 w ∧ bytesU bs = digits8 w :=
  PsLinesPredict.PredW.hitPrev (h.fnW h0) hb heq

/-- A hit at an id: under a prediction the eight bytes whose swap equals `r13` are the digits of `r12`. -/
theorem PredW.hit {r12 r13 : BitVec 64} (h : PredW r12 r13) {bs : List (BitVec 8)} (hb : bs.length = 8)
    (heq : X86WP.bswap64 (wordOfBytes .W64 bs) = r13) :
    ∃ w, 10 ^ 7 < w ∧ w < 10 ^ 8 ∧ r12 = BitVec.ofNat 64 w ∧ bytesU bs = digits8 w := by
  obtain ⟨w, h1, h2, h12, h13⟩ := h
  exact ⟨w, h1, h2, h12, bytes_of_enc8 hb (heq.trans h13)⟩

/-- The prediction after a hit whose last digit is not `9`: one up. -/
theorem PredW.next {r12 r13 : BitVec 64} (h : PredW r12 r13) (h9 : BitVec.setWidth 8 r13 ≠ 57#8) :
    PredW (r12 + 1#64) (r13 + 1#64) := by
  obtain ⟨w, h1, h2, h12, h13⟩ := h
  have hw9 : w % 10 ≠ 9 := by
    intro e
    apply h9
    rw [h13, enc8_low, e]
  refine ⟨w + 1, by omega, by omega, ?_, ?_⟩
  · rw [h12, BitVec.ofNat_add]
  · rw [h13]
    exact enc8_succ hw9

/-- The prediction registers the carry block reads: `r13 = enc8 w`, eight digits, and `r12 = w + 1`. -/
def CarryIn (r12 r13 : BitVec 64) : Prop :=
  ∃ w, 10 ^ 7 ≤ w ∧ w < 10 ^ 8 ∧ r12 = BitVec.ofNat 64 (w + 1) ∧ r13 = enc8 w

/-- After a hit, `r12` one up: what the carry block reads. -/
theorem PredW.carryIn {r12 r13 : BitVec 64} (h : PredW r12 r13) : CarryIn (r12 + 1#64) r13 := by
  obtain ⟨w, h1, h2, h12, h13⟩ := h
  refine ⟨w, by omega, h2, ?_, h13⟩
  rw [h12, BitVec.ofNat_add]

/-- After a number `v` of eight digits read at the bytes `bs`, `r12 = v + 1`: what the carry block reads. -/
theorem CarryIn.miss {v : Nat} (h1 : 10 ^ 7 ≤ v) (h2 : v < 10 ^ 8) {bs : List (BitVec 8)}
    (hb : bytesU bs = digits8 v) : CarryIn (BitVec.ofNat 64 v + 1#64) (X86WP.bswap64 (wordOfBytes .W64 bs)) := by
  refine ⟨v, h1, h2, ?_, enc8_of_bytes hb⟩
  rw [BitVec.ofNat_add]

/-- The carry block, `r13` not the word of `99999999`: the prediction of `w + 1`. -/
theorem CarryIn.carry {r12 r13 : BitVec 64} (h : CarryIn r12 r13) (ht : r13 ≠ 0x3939393939393939#64) :
    PredW r12 (carryW r13) := by
  obtain ⟨w, h1, h2, h12, h13⟩ := h
  have hw : w ≠ 99999999 := by
    rintro rfl
    exact ht (h13.trans enc8_top)
  refine ⟨w + 1, by omega, by omega, h12, ?_⟩
  rw [h13]
  exact carryW_enc8_succ (by omega)

/-- The prediction after a number `v` of eight digits read at the bytes `bs`, its last digit not `9`. -/
theorem PredW.miss {v : Nat} (h1 : 10 ^ 7 ≤ v) (h2 : v < 10 ^ 8) {bs : List (BitVec 8)}
    (hb : bytesU bs = digits8 v) (h9 : BitVec.setWidth 8 (X86WP.bswap64 (wordOfBytes .W64 bs)) ≠ 57#8) :
    PredW (BitVec.ofNat 64 v + 1#64) (X86WP.bswap64 (wordOfBytes .W64 bs) + 1#64) :=
  PredW.of_old (PsLinesPredict.PredW.miss h1 h2 hb h9)

/-- A prediction is a value of the invariant. -/
theorem PredW.pred {r12 r13 : BitVec 64} (h : PredW r12 r13) : Pred r12 r13 :=
  Or.inr h

end ConLecheX86.Hand.Prove.F1.PsLinesPred627
