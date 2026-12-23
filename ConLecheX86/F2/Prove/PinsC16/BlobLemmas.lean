import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.NatLemmas
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Link

namespace ConLecheX86.F2.Prove.PinsC16.Blob
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes StoreEnvOK StoreOK TabDec WGeo blobF_reads entriesF_L entriesF_append entriesF_close entriesF_comma entriesF_last entriesF_pre entriesF_reads entriesL entriesL_of_pre entriesL_of_pre_last entriesL_pre entriesPre entriesPre_nil entriesPre_snoc fresh_after fresh_grow fresh_growW fresh_of_intern fresh_of_intern0 fresh_of_intern1 fresh_of_intern2 fresh_of_internW fresh_refl fresh_trans fresh_transW pnBlobC pnEntryC pnIdnameC
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

/-! ## The literals of `pn_blob__lits` -/

def lit0 : List (BitVec 8) := [123#8, 34#8, 114#8, 111#8, 111#8, 116#8, 34#8, 58#8]
def lit1 : List (BitVec 8) := [44#8, 34#8, 101#8, 110#8, 116#8, 114#8, 105#8, 101#8, 115#8, 34#8, 58#8, 91#8, 10#8]
def lit2 : List (BitVec 8) := [44#8, 10#8]
def lit3 : List (BitVec 8) := [10#8, 93#8, 125#8, 10#8]

theorem blobLits_eq : Tabs.blobLits = lit0 ++ (lit1 ++ (lit2 ++ lit3)) := rfl

theorem lit_root : lit "\x7b\"root\":" = [123, 34, 114, 111, 111, 116, 34, 58] := by decide +kernel
theorem lit_entries : lit ",\"entries\":[" = [44, 34, 101, 110, 116, 114, 105, 101, 115, 34, 58, 91] := by
  decide +kernel

/-! ## Bytes -/

/-- A literal that is a prefix of the first `d` bytes is the first `|T|` bytes. -/
theorem take_of_prefix {T X : List (BitVec 8)} {d : Nat} (h : T <+: X.take d) :
    T.length ≤ d ∧ X.take T.length = T := by
  have hl := h.length_le
  rw [List.length_take] at hl
  refine ⟨by omega, ?_⟩
  have := List.prefix_iff_eq_take.mp h
  rw [List.take_take] at this
  rw [Nat.min_eq_left (by omega)] at this
  exact this.symm

/-- The byte `j` of a list whose first bytes are `T`. -/
theorem get_of_take {X T : List (BitVec 8)} (h : X.take T.length = T) {j : Nat} (hj : j < T.length) :
    ∃ hx : j < X.length, X[j] = T[j] := by
  have hl : T.length ≤ X.length := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  refine ⟨by omega, ?_⟩
  have e : (X.take T.length)[j]'(by rw [List.length_take]; omega) = X[j] := List.getElem_take ..
  rw [← e]
  simp only [h]

/-- No LF among the first `n` bytes and a LF at `e`: `n ≤ e`. -/
theorem le_of_lf {X : List (BitVec 8)} {n e : Nat} (he : X[e]? = some 0x0A#8) (hn : 0x0A#8 ∉ X.take n) :
    n ≤ e := by
  rcases Nat.lt_or_ge e n with h | h
  · exfalso; apply hn
    rw [List.mem_iff_getElem?]
    exact ⟨e, by simp only [List.getElem?_take, h, ↓reduceIte, he]⟩
  · exact h

/-- No LF among the first `n` bytes, as a fact about each of them. -/
theorem noLF_get {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (hn : n ≤ L.length) :
    ∀ j (hj : j < n), L[j]'(by omega) ≠ 0x0A#8 := by
  intro j hj he
  apply h
  rw [List.mem_iff_getElem]
  exact ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact he⟩

/-- The line after `n` bytes without a LF. -/
theorem line_drop_eq {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (hn : n ≤ L.length) :
    (line L).drop n = line (L.drop n) := by
  rw [line_drop hn (noLF_get h hn), List.drop_append]
  have hlen : (bytesU (L.take n)).length = n := by rw [bytesU_length, List.length_take]; omega
  rw [hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append]

/-- The line from the front, when the first bytes are `T` (none of them a LF). -/
theorem line_of_take {X T : List (BitVec 8)} (h : X.take T.length = T) (hT : 0x0A#8 ∉ T) :
    line X = bytesU T ++ line (X.drop T.length) := by
  have hl : T.length ≤ X.length := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  rw [line_drop hl (noLF_get (by rw [h]; exact hT) hl), h]

/-- The first `a` bytes, then `b` more, hold no LF. -/
theorem noLF_add {L : List (BitVec 8)} {a b : Nat} (h1 : 0x0A#8 ∉ L.take a) (h2 : 0x0A#8 ∉ (L.drop a).take b) :
    0x0A#8 ∉ L.take (a + b) := by
  rw [List.take_add]
  intro hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 h
  · exact h2 h

/-! ## The slice window -/

/-- The line invariant of the window from a cursor `c ≤ m` on. -/
theorem lineInv_win {B : List (BitVec 8)} {m c : Nat} (hB : B.length = m + 16) (hlf : B[m]? = some 0x0A#8)
    (hB64 : B.length < 2 ^ 64) (hc : c ≤ m) : LineInv (B.drop c) := by
  refine ⟨⟨m - c, ?_, by rw [List.length_drop]; omega⟩, by rw [List.length_drop]; omega⟩
  rw [List.getElem?_drop, show c + (m - c) = m by omega, hlf]

/-- The sentinel LF bounds a run without LF from the cursor. -/
theorem le_m_of_noLF {B : List (BitVec 8)} {m c n : Nat} (hlf : B[m]? = some 0x0A#8) (hc : c ≤ m)
    (hn : 0x0A#8 ∉ (B.drop c).take n) : c + n ≤ m := by
  have : (B.drop c)[m - c]? = some 0x0A#8 := by
    rw [List.getElem?_drop, show c + (m - c) = m by omega, hlf]
  have := le_of_lf this hn
  omega

/-- The window's lines are the slice's. -/
theorem linesAt_of_win {L : List (BitVec 8)} {k n : Nat} {ls : Lines} (h : LinesAt (L.take k) n ls)
    (hn : n ≤ k) (hk : k ≤ L.length) : LinesAt L n ls := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, ?_, h3⟩
  rw [List.take_take, Nat.min_eq_left hn] at h2
  exact h2

/-! ## The header line -/

/-- The header of a blob read: the root's text, the root `R` as M6's reference, the entries' text with nothing after
it on the line. -/
def HdrOK (B : List (BitVec 8)) (R : Nat) : Prop :=
  ∃ xs xs1, strip (lit "\x7b\"root\":") (line B) = some xs ∧ rdRef xs = some (.idx R, xs1) ∧
    strip (lit ",\"entries\":[") xs1 = some []

theorem rdNat_head {xs r : List UInt8} {v : Nat} (h : rdNat xs = some (v, r)) : xs.head? ≠ some 34 := by
  match xs, h with
  | [], h => simp [rdNat] at h
  | x :: xs, h =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq]
    intro hx
    subst hx
    simp [rdNat, isDigit] at h

theorem rdRef_of_rdNat {xs r : List UInt8} {v : Nat} (h : rdNat xs = some (v, r)) :
    rdRef xs = some (.idx v, r) := by
  have hn := rdNat_head h
  unfold rdRef
  rw [Ref.strip_none (by rw [Ref.lit_anon]; rfl) hn, Ref.strip_none (by rw [Ref.lit_lzero]; rfl) hn, h]
  rfl

theorem bytesU_lit0 : bytesU lit0 = lit "\x7b\"root\":" := by rw [lit_root]; rfl

theorem bytesU_lit1 : bytesU (lit1.take 12) = lit ",\"entries\":[" := by rw [lit_entries]; rfl

theorem lf_not_lit0 : 0x0A#8 ∉ lit0 := by decide

theorem lf_not_lit1 : 0x0A#8 ∉ lit1.take 12 := by decide

/-- **The header line** from what `pn_lit`, `ps_nat` and `pn_lit` gave: `{"root":`, the number `v` in `n` bytes,
`,"entries":[` and the LF. -/
theorem hdr_ok {B : List (BitVec 8)} {n v : Nat} (h0 : B.take 8 = lit0) (hnL : n ≤ (B.drop 8).length)
    (hlf : 0x0A#8 ∉ (B.drop 8).take n)
    (hp : ConLeche.Json.parseNumber (line (B.drop 8)) = some ((v : Int), (line (B.drop 8)).drop n))
    (h1 : (B.drop (8 + n)).take 13 = lit1) :
    HdrOK B v ∧ LinesAt B (8 + n + 13) [line B] := by
  have hl0 : lit0.length = 8 := rfl
  have hl1 : lit1.length = 13 := rfl
  have hline : line B = bytesU lit0 ++ line (B.drop 8) := by
    have := line_of_take (X := B) (T := lit0) (by rw [hl0]; exact h0) lf_not_lit0
    rwa [hl0] at this
  have hrest : (line (B.drop 8)).drop n = line (B.drop (8 + n)) := by
    rw [line_drop_eq hlf hnL, List.drop_drop]
  have h1' : (B.drop (8 + n)).take (lit1.take 12).length = lit1.take 12 := by
    have e : (lit1.take 12).length = 12 := rfl
    rw [e]
    have := congrArg (List.take 12) h1
    rw [List.take_take, Nat.min_eq_left (by decide)] at this
    exact this
  obtain ⟨hx13, hb12⟩ := get_of_take (X := B.drop (8 + n)) (T := lit1) (by rw [hl1]; exact h1)
    (j := 12) (by decide)
  have hlf12 : (B.drop (8 + n))[12] = 0x0A#8 := hb12
  have hline1 : line (B.drop (8 + n)) = lit ",\"entries\":[" := by
    rw [line_of_take h1' lf_not_lit1, bytesU_lit1]
    have e : (lit1.take 12).length = 12 := rfl
    rw [e, List.drop_drop, line_of_lf (L := B) (k := 8 + n + 12) (by rw [List.length_drop] at hx13; omega)
      (by rw [← hlf12, List.getElem_drop]), List.append_nil]
  have hnat : rdNat (line (B.drop 8)) = some (v, line (B.drop (8 + n))) := by
    rw [rdNat_of_parse hp, hrest]
  refine ⟨⟨line (B.drop 8), line (B.drop (8 + n)), ?_, rdRef_of_rdNat hnat, ?_⟩, ?_⟩
  · rw [hline, bytesU_lit0]; exact Ref.strip_app _ _
  · rw [hline1]; simpa using Ref.strip_app (lit ",\"entries\":[") []
  ·
    have hk : 8 + n + 12 < B.length := by rw [List.length_drop] at hx13; omega
    have hlfk : B[8 + n + 12] = 0x0A#8 := by rw [← hlf12, List.getElem_drop]
    have hno : 0x0A#8 ∉ B.take (8 + n + 12) := by
      refine noLF_add (noLF_add (by rw [h0]; exact lf_not_lit0) hlf) ?_
      have := congrArg (List.take 12) h1
      rw [List.take_take, Nat.min_eq_left (by decide)] at this
      rw [this]; exact lf_not_lit1
    exact (linesAt_one hk hlfk hno).1

/-! ## An entry line -/

/-- **An entry line with its comma**: the entry `en` in `n` bytes, then `,` and the LF. -/
theorem entry_comma {X : List (BitVec 8)} {n : Nat} {en : PEnt}
    (hr : rdEntry (line X) = some (en, (line X).drop n)) (hn : n ≤ X.length) (hlf : 0x0A#8 ∉ X.take n)
    (h2 : (X.drop n).take 2 = lit2) :
    rdEntryLine (line X) = some (en, true) ∧ LinesAt X (n + 2) [line X] := by
  obtain ⟨hx0, hb0⟩ := get_of_take (X := X.drop n) (T := lit2) h2 (j := 0) (by decide)
  obtain ⟨hx1, hb1⟩ := get_of_take (X := X.drop n) (T := lit2) h2 (j := 1) (by decide)
  rw [List.length_drop] at hx0 hx1
  have hb0' : X[n] = 44#8 := by
    have := hb0; rw [List.getElem_drop] at this; simpa [lit2] using this
  have hb1' : X[n + 1] = 0x0A#8 := by
    have := hb1; rw [List.getElem_drop] at this; simpa [lit2] using this
  have hrest : (line X).drop n = [44] := by
    rw [line_drop_eq hlf hn, line_of_ne (by omega) (by rw [hb0']; decide), line_of_lf (by omega) hb1', hb0']
    rfl
  refine ⟨?_, ?_⟩
  · rw [rdEntryLine_eq, hr, hrest]; rfl
  · have hno : 0x0A#8 ∉ X.take (n + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hb0']
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hlf, by decide⟩
    exact (linesAt_one (by omega) hb1' hno).1

/-- **The last entry line**: the entry `en` in `n` bytes, then the LF, then the closing line `]}`. -/
theorem entry_last {X : List (BitVec 8)} {n : Nat} {en : PEnt}
    (hr : rdEntry (line X) = some (en, (line X).drop n)) (hn : n ≤ X.length) (hlf : 0x0A#8 ∉ X.take n)
    (h3 : (X.drop n).take 4 = lit3) :
    rdEntryLine (line X) = some (en, false) ∧ LinesAt X (n + 4) [line X, lit "]}"] := by
  have g : ∀ j (hj : j < 4), ∃ hx : n + j < X.length, X[n + j] = lit3[j] := by
    intro j hj
    obtain ⟨hx, hb⟩ := get_of_take (X := X.drop n) (T := lit3) h3 (j := j) hj
    rw [List.length_drop] at hx
    exact ⟨by omega, by rw [List.getElem_drop] at hb; exact hb⟩
  obtain ⟨hx0, hb0⟩ := g 0 (by decide)
  obtain ⟨hx1, hb1⟩ := g 1 (by decide)
  obtain ⟨hx2, hb2⟩ := g 2 (by decide)
  obtain ⟨hx3, hb3⟩ := g 3 (by decide)
  have hb0' : X[n] = 0x0A#8 := hb0
  have hrest : (line X).drop n = [] := by rw [line_drop_eq hlf hn, line_of_lf (by omega) hb0']
  refine ⟨?_, ?_⟩
  · rw [rdEntryLine_eq, hr, hrest]; rfl
  · have hA : LinesAt X (n + 1) [line X] := (linesAt_one (by omega) hb0' hlf).1
    have hY1 : (X.drop (n + 1))[0]'(by rw [List.length_drop]; omega) = 93#8 := by
      rw [List.getElem_drop]; exact hb1
    have hY2 : (X.drop (n + 1))[1]'(by rw [List.length_drop]; omega) = 125#8 := by
      simp only [List.getElem_drop]; exact hb2
    have hY3 : (X.drop (n + 1))[2]'(by rw [List.length_drop]; omega) = 0x0A#8 := by
      simp only [List.getElem_drop]; exact hb3
    have htk : (X.drop (n + 1)).take 2 = [93#8, 125#8] := by
      rw [List.take_add_one, List.take_add_one, List.take_zero, List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
        List.getElem?_eq_getElem (by rw [List.length_drop]; omega), hY1, hY2]
      rfl
    have hno : 0x0A#8 ∉ (X.drop (n + 1)).take 2 := by rw [htk]; decide
    obtain ⟨hB, hl⟩ := linesAt_one (L := X.drop (n + 1)) (k := 2) (by rw [List.length_drop]; omega) hY3 hno
    have hl' : line (X.drop (n + 1)) = lit "]}" := by rw [hl, htk, lit_close]; rfl
    rw [hl'] at hB
    have := linesAt_append hA hB
    simpa [show n + 1 + (2 + 1) = n + 4 by omega] using this

/-! ## The entry slots -/

/-- One more entry's slot written at the next index. -/
theorem TmpOK.push {tmp : List (BitVec 64)} {tab : Array HVal} {v : HVal} (h : TmpOK tmp tab)
    (hlt : tab.size < 131072) (hlen : tmp.length = 131072) (hv : hdlOf v < 2 ^ 32) :
    TmpOK (tmp.set tab.size (slotOf v)) (tab.push v) := by
  refine ⟨by rw [Array.size_push]; omega, ?_⟩
  intro j hj
  rw [Array.size_push] at hj
  rcases Nat.lt_or_ge j tab.size with h1 | h1
  · rw [Array.getElem_push_lt h1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      ← List.getD_eq_getElem?_getD]
    exact h.2 j h1
  · have e : j = tab.size := by omega
    subst e
    rw [Array.getElem_push_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    exact ⟨rfl, hv⟩

/-- The root: an entry of sort 3 is an expression entry, and M6's lookup gives its handle. -/
theorem getEH_of_sort {tab : Array HVal} {R : Nat} (hR : R < tab.size) (hs : sortOf tab[R] = 3) :
    getEH tab (.idx R) = some (hdlOf tab[R]) := by
  have e : tab[R]? = some tab[R] := Array.getElem?_eq_getElem hR
  generalize tab[R] = y at e hs ⊢
  cases y <;> simp_all [getEH, sortOf, hdlOf]

end ConLecheX86.F2.Prove.PinsC16.Blob
