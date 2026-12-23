import ConLecheX86.Hand.Prove.F1.PsLinesPredict

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Hand.Prove.F1.PsLinesPred2

open ConLecheX86.Prove.F1 (bytesU line)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN HitN)

/-- The eight bytes that end at the last of the digits, after the bytes `pre`: for `n ≤ 7` the bytes are
`pre ++ digitsN n v` (`pre` of `8 - n` bytes), for `n = 9` the last eight digits. -/
def win8 (pre : List UInt8) (n v : Nat) : List UInt8 :=
  (pre ++ digitsN n v).drop (pre.length + n - 8)

def Pred2V (img : BitVec 64) (val : BitVec 32) (fb : BitVec 8) (off : BitVec 64) : Prop :=
  ∃ (v n : Nat) (pre : List UInt8), 3 ≤ n ∧ n ≤ 9 ∧ n ≠ 8 ∧ 10 ^ (n - 1) ≤ v ∧ v < 10 ^ n ∧ pre.length = 8 - n ∧
    val = BitVec.ofNat 32 v ∧ off = BitVec.ofNat 64 n - 8#64 ∧ fb = ((digitsN n v).headD 0).toBitVec ∧
    img = X86WP.bswap64 (wordOfBytes .W64 ((win8 pre n v).map UInt8.toBitVec))

/-- The second prediction: none (`img = 0`, `off = 0` and `fb` not `0`, which no field matches) or a valid one. -/
def Pred2 (img : BitVec 64) (val : BitVec 32) (fb : BitVec 8) (off : BitVec 64) : Prop :=
  (img = 0#64 ∧ off = 0#64 ∧ fb ≠ 0#8) ∨ Pred2V img val fb off

/-- The three locals at `r` (the stack pointer in the line loop): the cells and the invariant. -/
def P2Cells (r : BitVec 64) : SepProp :=
  sepExists fun img : BitVec 64 => sepExists fun val : BitVec 32 => sepExists fun fb : BitVec 8 =>
    sepExists fun off : BitVec 64 =>
      ⌜Pred2 img val fb off⌝ ∗ (r ↦₆₄ img) ∗ ((r + 8#64) ↦₃₂ val) ∗ ((r + 12#64) ↦₈ fb) ∗
        memRegion (r + 13#64) 3 ∗ ((r + 16#64) ↦₆₄ off)

/-! ## Bytes, words and digits -/

/-- The bit vectors of the bytes `bytesU L` are `L`. -/
theorem map_toBitVec_bytesU (L : List (BitVec 8)) : (bytesU L).map UInt8.toBitVec = L := by
  simp [bytesU, List.map_map, Function.comp_def]

/-- `bytesU` of the bit vectors of bytes `l` is `l`. -/
theorem bytesU_map_toBitVec (l : List UInt8) : bytesU (l.map UInt8.toBitVec) = l := by
  simp [bytesU, List.map_map, Function.comp_def]

/-- `win8 pre n v` has eight bytes when `pre` has `8 - n`. -/
theorem win8_length {pre : List UInt8} {n v : Nat} (hpre : pre.length = 8 - n) : (win8 pre n v).length = 8 := by
  simp only [win8, List.length_drop, List.length_append, PsLinesPredict.digitsN_length, hpre]
  omega

/-- A number con-leche reads at the field `L` (`n` bytes, no LF among them, a value of at least `1`): its bytes are
the `n` digits of `v`, and `v` has `n` digits. -/
theorem parse_digitsN {L : List (BitVec 8)} {n v : Nat}
    (hp : ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n)) (hn : n ≤ L.length)
    (hno : 0x0A#8 ∉ L.take n) (h1 : 1 ≤ v) :
    bytesU (L.take n) = digitsN n v ∧ 10 ^ (n - 1) ≤ v ∧ v < 10 ^ n ∧ 1 ≤ n := by
  obtain ⟨s, hs, hst, _⟩ := ConLeche.Json.parseNumber_sound hp
  have hsplit := ConLecheX86.Prove.F1.line_drop hn (PsLinesPredict.ne_lf_of_not_mem_take hn hno)
  have hnl : n ≤ (line L).length := by
    rw [hsplit, List.length_append, ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega
  have hsl : s.length = n := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_drop] at this
    omega
  have htake : s = bytesU (L.take n) := by
    have e1 : (line L).take n = s := by rw [hs, List.take_left' hsl]
    have e2 : (line L).take n = bytesU (L.take n) := by
      rw [hsplit, List.take_left' (by rw [ConLecheX86.Prove.F1.bytesU_length, List.length_take]; omega)]
    rw [← e1, e2]
  generalize hz : (v : Int) = z at hst
  cases hst with
  | neg hi => omega
  | @nonneg _ m hi =>
    have hm : m = v := by omega
    subst hm
    cases hi with
    | zero => omega
    | @digits d ds hd1 hd2 hds =>
      have hall : ∀ c ∈ d :: ds, ConLeche.Json.IsDigit c := by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨by u8omega, hd2⟩
        · exact hds c hc
      have hlt := PsLinesPredict.digitsValue_lt (d :: ds) hall
      have hge := PsLinesPredict.digitsValue_ge (ds := ds) hd1
      have hdn := PsLinesPredict.digitsN_digitsValue _ (d :: ds) rfl hall
      rw [hsl] at hlt hdn
      have hn1 : n - 1 = ds.length := by simp at hsl; omega
      refine ⟨?_, ?_, hlt, by simp at hsl; omega⟩
      · rw [← htake, hdn]
      · rw [hn1]; exact hge

/-! ## The facts the sites use (statements) -/

end ConLecheX86.Hand.Prove.F1.PsLinesPred2
