import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Env.Halves

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Env.Halves (halves)
open ConLecheX86.Prove.F11.G2

namespace ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **A read from `S`**: in every memory `S ∗ F` the `w.bytes` bytes at `ea` hold `v`, and they may be read. -/
def RdFrom (S : SepProp) (ea : BitVec 64) (w : Width) (v : w.type) : Prop :=
  (∀ F : SepProp, X86WP.MemRd (Satisfies (S ∗ F)) ea w v) ∧ RdOK ea w.bytes

/-- **A load through `RdFrom`**: the factor `S` of the memory, and the read fact as a hypothesis. -/
@[xside] theorem MemRd.of_rdFrom {P F S : SepProp} {ea : BitVec 64} {w : Width} {v : w.type}
    (h : P ⊢ S ∗ F) (hr : RdFrom S ea w v) : X86WP.MemRd (Satisfies P) ea w v := by
  intro m hm
  exact hr.1 F m (Satisfies.mono h hm)

/-- **The words `ws` at `A`, read in `S`** at each width the text uses: the word, its low and high halves, its
low byte. -/
def SrcWords (S : SepProp) (A : BitVec 64) (ws : List (BitVec 64)) : Prop :=
  ∀ i, i < ws.length →
    RdFrom S (A + BitVec.ofNat 64 (8 * i)) .W64 (ws.getD i 0#64) ∧
    RdFrom S (A + BitVec.ofNat 64 (8 * i)) .W32 ((ws.getD i 0#64).setWidth 32) ∧
    RdFrom S (A + BitVec.ofNat 64 (8 * i + 4)) .W32 (((ws.getD i 0#64) >>> 32).setWidth 32) ∧
    RdFrom S (A + BitVec.ofNat 64 (8 * i)) .W8 ((ws.getD i 0#64).setWidth 8)

/-! ## Lemmas: reads through a piece, a run of words, the cells of one list -/

/-- A read from a piece `S'` of `S` (`S ⊢ S' ∗ G`) is a read from `S`. -/
theorem RdFrom.of_ent {S S' G : SepProp} {ea : BitVec 64} {w : Width} {v : w.type} (h : S ⊢ S' ∗ G)
    (hr : RdFrom S' ea w v) : RdFrom S ea w v := by
  refine ⟨fun F m hm => hr.1 (G ∗ F) m (Satisfies.mono ?_ hm), hr.2⟩
  refine SepProp.entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]
  exact SepProp.entails_refl _

/-- The words read from a piece `S'` of `S` are read from `S`. -/
theorem SrcWords.of_ent {S S' G : SepProp} {A : BitVec 64} {ws : List (BitVec 64)} (h : S ⊢ S' ∗ G)
    (hw : SrcWords S' A ws) : SrcWords S A ws := fun i hi =>
  let ⟨h1, h2, h3, h4⟩ := hw i hi
  ⟨h1.of_ent h, h2.of_ent h, h3.of_ent h, h4.of_ent h⟩

/-- A run of read words (`n` words from word `o`) is read words. -/
theorem SrcWords.sub {S : SepProp} {A : BitVec 64} {ws : List (BitVec 64)} (hw : SrcWords S A ws) (o n : Nat)
    (hn : o + n ≤ ws.length) : SrcWords S (A + BitVec.ofNat 64 (8 * o)) ((ws.drop o).take n) := by
  intro i hi
  have hi' : i < n := by simp only [List.length_take, List.length_drop] at hi; omega
  have e1 : A + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * i) = A + BitVec.ofNat 64 (8 * (o + i)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  have e2 : A + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * i + 4) =
      A + BitVec.ofNat 64 (8 * (o + i) + 4) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  have e3 : ((ws.drop o).take n).getD i 0#64 = ws.getD (o + i) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi', ite_true]
  rw [e1, e2, e3]
  exact hw (o + i) (by omega)

/-- **The words of a read-write list are read in it** (it may be read). -/
theorem srcWords_words (A : BitVec 64) (ws : List (BitVec 64)) (hacc : RdOK A (8 * ws.length)) :
    SrcWords (A ↦₆₄* ws) A ws := by
  intro i hi
  have hc : ∀ F : SepProp, (A ↦₆₄* ws) ∗ F ⊢ ((A + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws.getD i 0#64) ∗
      (((A ↦₆₄* ws.take i) ∗ ((A + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄* ws.drop (i + 1))) ∗ F) := by
    intro F
    rw [ConLecheX86.Prove.Store.words_cell A ws i hi, sepConj_assoc]
    exact SepProp.entails_refl _
  have e4 : A + BitVec.ofNat 64 (8 * i + 4) = A + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine ⟨⟨fun F => X86WP.Heap.MemRd.of_pts64 (hc F), hacc.sub (8 * i) 8 (by omega)⟩,
    ⟨fun F => X86WP.Heap.MemRd.of_pts64_low (w := .W32) (hc F), hacc.sub (8 * i) 4 (by omega)⟩,
    ⟨fun F => ?_, hacc.sub (8 * i + 4) 4 (by omega)⟩,
    ⟨fun F => X86WP.Heap.MemRd.of_pts64_low (w := .W8) (hc F), hacc.sub (8 * i) 1 (by omega)⟩⟩
  rw [e4]
  have hr := X86WP.Heap.MemRd.of_pts64_at (off := 4) (w := .W32) (hc F) (by decide)
  rw [X86WP.Heap.wordOfBytes_bytesW64 _ 4 .W32 (by decide)] at hr
  exact hr

omit [XHost] in
/-- A read-only list at one of its words: the word, and the words before and after it. -/
theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  rw [wordsRO_split a ws j, List.length_take, Nat.min_eq_left (by omega), List.drop_eq_getElem_cons hj,
    pointsToWords64RO_cons, sepConj_left_comm]
  have e : ws.getD j 0#64 = ws[j] := by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  rw [e]

/-- **The words of a read-only list are read in it** (it may be read). -/
theorem srcWords_wordsRO (A : BitVec 64) (ws : List (BitVec 64)) (hacc : RdOK A (8 * ws.length)) :
    SrcWords (A ↦₆₄ᵣ* ws) A ws := by
  intro i hi
  have hc : ∀ F : SepProp, (A ↦₆₄ᵣ* ws) ∗ F ⊢ ((A + BitVec.ofNat 64 (8 * i)) ↦₆₄ᵣ ws.getD i 0#64) ∗
      (((A ↦₆₄ᵣ* ws.take i) ∗ ((A + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ᵣ* ws.drop (i + 1))) ∗ F) := by
    intro F
    rw [wordsRO_cell A ws i hi, sepConj_assoc]
    exact SepProp.entails_refl _
  have e4 : A + BitVec.ofNat 64 (8 * i + 4) = A + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine ⟨⟨fun F => X86WP.Heap.MemRd.of_pts64RO (hc F), hacc.sub (8 * i) 8 (by omega)⟩,
    ⟨fun F => X86WP.Heap.MemRd.of_pts64RO_low (w := .W32) (hc F), hacc.sub (8 * i) 4 (by omega)⟩,
    ⟨fun F => ?_, hacc.sub (8 * i + 4) 4 (by omega)⟩,
    ⟨fun F => X86WP.Heap.MemRd.of_pts64RO_low (w := .W8) (hc F), hacc.sub (8 * i) 1 (by omega)⟩⟩
  rw [e4]
  have hr := X86WP.Heap.MemRd.of_pts64RO_at (off := 4) (w := .W32) (hc F) (by decide)
  rw [X86WP.Heap.wordOfBytes_bytesW64 _ 4 .W32 (by decide)] at hr
  exact hr

omit [XHost] in
/-- A chunk of `R` is a piece of `ROCells R`. -/
theorem roCells_mem {R : RO} {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) :
    ∃ G, ROCells R ⊢ (c.1 ↦₆₄ᵣ* c.2) ∗ G := by
  induction R with
  | nil => cases hc
  | cons d R ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨ROCells R, SepProp.entails_refl _⟩
    · obtain ⟨G, hG⟩ := ih hc
      refine ⟨(d.1 ↦₆₄ᵣ* d.2) ∗ G, ?_⟩
      simp only [ROCells]
      refine SepProp.entails_trans (sepConj_mono_right hG) ?_
      rw [sepConj_left_comm]
      exact SepProp.entails_refl _

/-- A chunk of `R` may be read. -/
theorem roAcc_mem {R : RO} (hR : ROAcc R) {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons d R ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hR.1
    · exact ih hR.2 hc

omit [XHost] in
/-- A record of `W` is a piece of `WRCells W`. -/
theorem wrCells_mem {W : WR} {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ W) :
    ∃ G, WRCells W ⊢ (c.1 ↦₆₄* c.2) ∗ G := by
  induction W with
  | nil => cases hc
  | cons d W ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨WRCells W, SepProp.entails_refl _⟩
    · obtain ⟨G, hG⟩ := ih hc
      refine ⟨(d.1 ↦₆₄* d.2) ∗ G, ?_⟩
      simp only [WRCells]
      refine SepProp.entails_trans (sepConj_mono_right hG) ?_
      rw [sepConj_left_comm]
      exact SepProp.entails_refl _

/-- A record of `W` may be read. -/
theorem wrAcc_mem {W : WR} (hW : WRAcc W) {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ W) :
    RdOK c.1 (8 * c.2.length) := by
  induction W with
  | nil => cases hc
  | cons d W ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hW.1
    · exact ih hW.2 hc

/-- **A `RunIn` run is read in `x.src`** (the proof of `srcWords_run`, placed here for `srcWords_list`). -/
theorem srcWords_runIn (x : CmE) {A : BitVec 64} {ws : List (BitVec 64)} (h : RunIn x.b x.R x.W A ws)
    (hacc : x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) : SrcWords x.src A ws := by
  obtain ⟨hb, hR, hW⟩ := hacc
  rcases h with ⟨l, rfl, hl, hws⟩ | ⟨c, hc, o, rfl, hl, hws⟩ | ⟨c, hc, o, rfl, hl, hws⟩
  · have hs := (srcWords_wordsRO x.b.bb x.b.bw hb).sub l ws.length hl
    rw [← hws] at hs
    refine hs.of_ent (G := (x.D ↦₆₄* x.dw) ∗ ROCells x.R ∗ WRCells x.W) ?_
    unfold CmE.src
    rw [sepConj_left_comm]
    exact SepProp.entails_refl _
  · have hs := (srcWords_wordsRO c.1 c.2 (roAcc_mem hR hc)).sub o ws.length hl
    rw [← hws] at hs
    obtain ⟨G, hG⟩ := roCells_mem hc
    refine (hs.of_ent hG).of_ent (G := (x.D ↦₆₄* x.dw) ∗ x.b.cells ∗ WRCells x.W) ?_
    unfold CmE.src
    xent
  · have hs := (srcWords_words c.1 c.2 (wrAcc_mem hW hc)).sub o ws.length hl
    rw [← hws] at hs
    obtain ⟨G, hG⟩ := wrCells_mem hc
    refine (hs.of_ent hG).of_ent (G := (x.D ↦₆₄* x.dw) ∗ x.b.cells ∗ ROCells x.R) ?_
    unfold CmE.src
    xent

omit [XHost] in
/-- The halves of word `i`: u32 `2 i` is its low half, `2 i + 1` its high half. -/
theorem halves_getD (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (halves ws).getD (2 * i) 0#32 = (ws.getD i 0#64).setWidth 32 ∧
      (halves ws).getD (2 * i + 1) 0#32 = ((ws.getD i 0#64) >>> 32).setWidth 32 := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [halves, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
      constructor
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    | succ i =>
      have := ih i (by simp only [List.length_cons] at hi; omega)
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 1 + 1 from rfl]
      simp only [halves, List.getD_cons_succ]
      exact this

omit [XHost] in
theorem u32At_take_drop (ws : List (BitVec 64)) (l n j : Nat) (hj : j / 2 < n) :
    (ConLecheX86.Prove.F11.u32At ((ws.drop l).take n) j).toNat = ConLecheX86.Prove.F1.Decl.u32At ws l j := by
  have e : ((ws.drop l).take n).getD (j / 2) 0#64 = ws.getD (l + j / 2) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ite_true]
  unfold ConLecheX86.Prove.F11.u32At ConLecheX86.Prove.F1.Decl.u32At
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · simp only [h, ite_true, lo32, e, BitVec.toNat_setWidth, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · simp only [h, hi32, e, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mul_one, Nat.one_ne_zero, ite_false]

/-- The `j`-th u32 of a word run. -/
theorem srcWords_u32 {S : SepProp} {A : BitVec 64} {ws : List (BitVec 64)} (h : SrcWords S A ws) {j : Nat}
    (hj : j < 2 * ws.length) :
    RdFrom S (A + BitVec.ofNat 64 (4 * j)) .W32 ((halves ws).getD j 0#32) := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · have hi : i < ws.length := by omega
    rw [show 4 * (2 * i) = 8 * i by omega, (halves_getD ws i hi).1]
    exact (h i hi).2.1
  · have hi : i < ws.length := by omega
    rw [show 4 * (2 * i + 1) = 8 * i + 4 by omega, (halves_getD ws i hi).2]
    exact (h i hi).2.2.1

/-- **The descriptor's words.** -/
theorem srcWords_dw (x : CmE) (hacc : RdOK x.D (8 * x.dw.length)) : SrcWords x.src x.D x.dw := by
  refine (srcWords_words x.D x.dw hacc).of_ent (G := x.b.cells ∗ ROCells x.R ∗ WRCells x.W) ?_
  unfold CmE.src
  exact SepProp.entails_refl _

/-- **A `ListIn` list** (BLOCK below its top, a chunk, or a whole word record) is the words of a counted u32 list
(KCallees' `LpsAt`), read in `x.src`. -/
theorem srcWords_list (x : CmE) {L : BitVec 64} {hs : List ConLecheX86.Model.Handle}
    (h : ListIn x.b x.R x.W L hs) (ht : x.b.top ≤ x.b.bw.length)
    (hacc : x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) :
    ∃ lw, SrcWords x.src L lw ∧ LpsAt hs lw := by
  rcases h with ⟨l, hL, hl0, hc, hhs⟩ | ⟨lw, hin, hlps⟩ | ⟨c, hc, hcL, hlps⟩
  · unfold ConLecheX86.Prove.F1.Decl.lpsWords at hl0
    have hlen : ((x.b.bw.drop l).take ((hs.length + 2) / 2)).length = (hs.length + 2) / 2 := by
      simp only [List.length_take, List.length_drop]; omega
    refine ⟨(x.b.bw.drop l).take ((hs.length + 2) / 2), srcWords_runIn x (Or.inl ⟨l, hL, ?_, ?_⟩) hacc,
      hlen, ?_, ?_⟩
    · rw [hlen]; omega
    · rw [hlen]
    · rw [u32At_take_drop _ _ _ 0 (by omega)]; exact hc
    · intro j hj
      rw [u32At_take_drop _ _ _ (j + 1) (by omega)]; exact hhs j hj
  · exact ⟨lw, srcWords_runIn x (Or.inr (Or.inl hin)) hacc, hlps⟩
  · refine ⟨c.2, srcWords_runIn x (Or.inr (Or.inr ⟨c, hc, 0, ?_, by simp, by simp⟩)) hacc, hlps⟩
    rw [Nat.mul_zero, BitVec.add_zero, hcL]

/-- **A `RunIn` run** is read in `x.src`. -/
theorem srcWords_run (x : CmE) {A : BitVec 64} {ws : List (BitVec 64)} (h : RunIn x.b x.R x.W A ws)
    (hacc : x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) : SrcWords x.src A ws :=
  srcWords_runIn x h hacc

end ConLecheX86.Prove.F11.Blk
