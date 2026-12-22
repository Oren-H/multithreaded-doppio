import ConLecheX86.Hand.Prove.F1.PsLinesPredict

open X86WP.Heap

namespace ConLecheX86.Hand.Prove.F1.PsLinesPredict

open ConLecheX86.Prove.F1 (bytesU line)

/-- A hit at an id: under a valid prediction the eight bytes whose swap equals `r13` are the digits of `r12`. -/
theorem PredW.hit {r12 r13 : BitVec 64} (h : PredW r12 r13) {bs : List (BitVec 8)} (hb : bs.length = 8)
    (heq : X86WP.bswap64 (wordOfBytes .W64 bs) = r13) :
    ∃ w, 10 ^ 7 < w ∧ w < 10 ^ 8 ∧ r12 = BitVec.ofNat 64 w ∧ bytesU bs = digits8 w := by
  obtain ⟨w, h1, h2, _, h12, h13⟩ := h
  exact ⟨w, h1, h2, h12, bytes_of_enc8 hb (heq.trans h13)⟩

/-- A hit at the function's place: the eight bytes whose swap equals `r13 - 1` are the digits of `r12 - 1`. -/
theorem PredW.hitPrev {r12 r13 : BitVec 64} (h : PredW r12 r13) {bs : List (BitVec 8)} (hb : bs.length = 8)
    (heq : X86WP.bswap64 (wordOfBytes .W64 bs) = r13 - 1#64) :
    ∃ w, 10 ^ 7 ≤ w ∧ w < 10 ^ 8 ∧ r12 - 1#64 = BitVec.ofNat 64 w ∧ bytesU bs = digits8 w := by
  obtain ⟨w, h1, h2, h0, h12, h13⟩ := h
  refine ⟨w - 1, by omega, by omega, ?_, bytes_of_enc8 hb ?_⟩
  · rw [h12]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : w < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64)]
    omega
  · rw [heq, h13, enc8_pred h0]

/-- The prediction after a hit whose last digit is not `9`: one up. -/
theorem PredW.next {r12 r13 : BitVec 64} (h : PredW r12 r13) (h9 : BitVec.setWidth 8 r13 ≠ 57#8) :
    PredW (r12 + 1#64) (r13 + 1#64) := by
  obtain ⟨w, h1, h2, _, h12, h13⟩ := h
  have hw9 : w % 10 ≠ 9 := by
    intro e
    apply h9
    rw [h13, enc8_low, e]
  have := PredW.succ (Nat.le_of_lt h1) h2 hw9
  rw [h12, h13]
  exact this

/-- The prediction after a number `v` of eight digits read at the bytes `bs`, its last digit not `9`. -/
theorem PredW.miss {v : Nat} (h1 : 10 ^ 7 ≤ v) (h2 : v < 10 ^ 8) {bs : List (BitVec 8)}
    (hb : bytesU bs = digits8 v) (h9 : BitVec.setWidth 8 (X86WP.bswap64 (wordOfBytes .W64 bs)) ≠ 57#8) :
    PredW (BitVec.ofNat 64 v + 1#64) (X86WP.bswap64 (wordOfBytes .W64 bs) + 1#64) := by
  have e := enc8_of_bytes hb
  have hv9 : v % 10 ≠ 9 := by
    intro h
    apply h9
    rw [e, enc8_low, h]
  rw [e]
  exact PredW.succ h1 h2 hv9

end ConLecheX86.Hand.Prove.F1.PsLinesPredict
