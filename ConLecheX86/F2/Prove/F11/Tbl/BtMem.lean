import ConLecheX86.F2.Prove.F11.Tbl.BtModel
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Env.Halves (halves join32 halves_join length_join32 u32At_join32 words_halves extract_lo
  extract_hi append_toNat)
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

/-! ## Owned bytes and words -/

theorem cells_words (a : BitVec 64) (n : Nat) :
    cells a n ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    rw [cells_zero]
    refine entails_trans (pure_intro (P := emp) (show ([] : List (BitVec 64)).length = 0 from rfl)) ?_
    exact sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = 0⌝ ∗ (a ↦₆₄* ws)) []
  | succ n ih =>
    rw [cells_succ]
    refine sepExists_elim fun v => ?_
    refine entails_trans (sepConj_mono_right (ih (a + 8#64))) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans (pure_intro (P := (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄* ws))
      (show (v :: ws).length = n + 1 by simp [hl])) ?_
    exact sepExists_intro (P := fun ws' : List (BitVec 64) => ⌜ws'.length = n + 1⌝ ∗ (a ↦₆₄* ws')) (v :: ws)

theorem words_cells (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) ⊢ cells a ws.length := by
  induction ws generalizing a with
  | nil => exact entails_refl _
  | cons w ws ih =>
    rw [pointsToWords64_cons, List.length_cons, cells_succ]
    refine entails_trans (sepConj_mono_right (ih (a + 8#64))) ?_
    exact sepExists_intro (P := fun v => (a ↦₆₄ v) ∗ cells (a + 8#64) ws.length) w

theorem memRegion_words (a : BitVec 64) (n : Nat) (h : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  rw [memRegion_cells a n h]; exact cells_words a n

theorem words_memRegion (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [memRegion_cells a _ h]; exact words_cells a ws

/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

/-! ## The words of a projection table -/

theorem setWidth32_eq_extract (w : BitVec 64) : BitVec.setWidth 32 w = w.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

theorem setWidth32_shr_eq_extract (w : BitVec 64) : BitVec.setWidth 32 (w >>> 32) = w.extractLsb' 32 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

/-- The four cells of a table's head and the u32 cells after it are the table's words. -/
theorem tab_words (T : BitVec 64) (c f : BitVec 32) (p : BitVec 64) (vs : List (BitVec 32))
    (hev : vs.length % 2 = 0) :
    ((T ↦₃₂ c) ∗ ((T + 4#64) ↦₃₂ f) ∗ ((T + 8#64) ↦₆₄ p) ∗ ((T + 16#64) ↦₃₂* vs)) =
      (T ↦₆₄* ((f ++ c) :: p :: join32 vs)) := by
  rw [pointsToWords64_cons, pointsToWords64_cons, words_halves, halves_join vs hev,
    show T + 8#64 + 8#64 = T + 16#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (T ↦₆₄ (f ++ c)) = ((T ↦₃₂ c) ∗ ((T + 4#64) ↦₃₂ f)) by rw [pointsTo64_halves, extract_lo, extract_hi]]
  simp only [sepConj_assoc]

theorem lo32_append (c f : BitVec 32) (r : List (BitVec 64)) : lo32 ((f ++ c) :: r) 0 = c := by
  show BitVec.setWidth 32 (f ++ c) = c
  rw [setWidth32_eq_extract, extract_lo]

theorem hi32_append (c f : BitVec 32) (r : List (BitVec 64)) : hi32 ((f ++ c) :: r) 0 = f := by
  show BitVec.setWidth 32 ((f ++ c) >>> 32) = f
  rw [setWidth32_shr_eq_extract, extract_hi]

/-- The u32 number `4 + j` of a table's words is the `j`-th cell after its head. -/
theorem u32At_tab (c f : BitVec 32) (p : BitVec 64) (vs : List (BitVec 32)) (hev : vs.length % 2 = 0) (j : Nat)
    (hj : j < vs.length) : u32At ((f ++ c) :: p :: join32 vs) (4 + j) = vs.getD j 0#32 := by
  refine Eq.trans ?_ (u32At_join32 vs hev j hj)
  unfold u32At
  have e : (4 + j) / 2 = j / 2 + 2 := by lia
  rw [e]
  simp only [lo32, hi32, List.getD_cons_succ]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [if_pos (by lia), h, Nat.mul_zero, setWidth32_eq_extract]; rfl
  · rw [if_neg (by lia), h, Nat.mul_one, setWidth32_shr_eq_extract]; rfl

/-- **A table in its words**: the head `c`, `f`, `p` and the bodies `bs` (as u32, then a pad of `nF % 2` cells). -/
theorem tabAt_of (t : ProjTableH) (c f : BitVec 32) (p : BitVec 64) (pad : List (BitVec 32))
    (hc : c.toNat = t.ctor) (hf : f.toNat = t.numFields) (hp : p.toNat = t.numParams)
    (hsz : t.bodies.size = t.numFields) (hpad : pad.length = t.numFields % 2) (hb : ∀ b ∈ t.bodies.toList, b < 2 ^ 32) :
    TabAt t ((f ++ c) :: p :: join32 (u32s t.bodies.toList ++ pad)) := by
  have hl : (u32s t.bodies.toList ++ pad).length = t.numFields + t.numFields % 2 := by
    simp [u32s, hsz, hpad]
  have hev : (u32s t.bodies.toList ++ pad).length % 2 = 0 := by rw [hl]; lia
  refine ⟨?_, ?_, ?_, ?_, hsz, ?_⟩
  · rw [List.length_cons, List.length_cons, length_join32 _ hev, hl]; lia
  · rw [lo32_append]; exact hc
  · rw [hi32_append]; exact hf
  · exact hp
  · intro j hj
    rw [u32At_tab c f p _ hev j (by rw [hl]; lia), List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [u32s]; lia)]
    simp only [u32s, List.getElem?_map, Array.getElem?_toList]
    rw [Array.getElem?_eq_getElem hj]
    simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (hb _ (Array.getElem_mem_toList hj))

/-! ## The record before member `i` -/

def TQPart (pa : BitVec 64) (p : BlockShape) (es : List (Option ProjTableH)) (q : BitVec 64)
    (ws : List (BitVec 64)) : Prop :=
  es.length ≤ p.members.length ∧ p.members.length + 1 ≤ ws.length ∧ ws.getD 0 0#64 = pa ∧
    ∀ i (hi : i < es.length), TQEntry p q ws i es[i]

/-- An entry is kept by a change of the words that keeps its word and the words from `k + 1` on. -/
theorem TQEntry.agree {p : BlockShape} {q : BitVec 64} {ws ws' : List (BitVec 64)} {i : Nat}
    {e : Option ProjTableH} (h : TQEntry p q ws i e) (hi : 1 + i < ws.length) (hl : ws.length ≤ ws'.length)
    (hag : ∀ j, j < ws.length → (j = 1 + i ∨ p.members.length + 1 ≤ j) → ws'.getD j 0#64 = ws.getD j 0#64) :
    TQEntry p q ws' i e := by
  cases e with
  | none =>
    show ws'.getD (1 + i) 0#64 = 0#64
    rw [hag _ hi (Or.inl rfl)]; exact h
  | some t =>
    obtain ⟨h1, h2, h3, o, ho, hko, hol, htab⟩ := h
    refine ⟨h1, h2, h3, o, by rw [hag _ hi (Or.inl rfl)]; exact ho, hko, by lia, ?_⟩
    have e : (ws'.drop o).take (tabWords t.numFields) = (ws.drop o).take (tabWords t.numFields) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; lia
      · intro j h1' h2'
        simp only [List.length_take, List.length_drop] at h1' h2'
        simp only [List.getElem_take, List.getElem_drop]
        have a1 := hag (o + j) (by lia) (Or.inr (by lia))
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia),
          List.getElem?_eq_getElem (by lia)] at a1
        exact a1
    rw [e]; exact htab

theorem TQPart.init (pa q : BitVec 64) (p : BlockShape) (ws : List (BitVec 64)) (hl : ws.length = p.members.length) :
    TQPart pa p [] q (pa :: ws) :=
  ⟨Nat.zero_le _, by simp [hl], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem getD_set_ne2 {ws : List (BitVec 64)} {m j : Nat} {v : BitVec 64} (h : j ≠ m) :
    (ws.set m v).getD j 0#64 = ws.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem getD_append_left {ws more : List (BitVec 64)} {j : Nat} (h : j < ws.length) :
    (ws ++ more).getD j 0#64 = ws.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The word of the member at hand is written: the entries before it are kept. -/
theorem TQPart.set {pa q : BitVec 64} {p : BlockShape} {es : List (Option ProjTableH)} {ws : List (BitVec 64)}
    (h : TQPart pa p es q ws) (hi : es.length < p.members.length) (v : BitVec 64) :
    TQPart pa p es q (ws.set (1 + es.length) v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by rw [List.length_set]; exact h2, by rw [getD_set_ne2 (by lia)]; exact h3, fun i hi' => ?_⟩
  refine TQEntry.agree (h4 i hi') (by lia) (by rw [List.length_set]; exact Nat.le_refl _) fun j _ hj => getD_set_ne2 (by lia)

theorem TQPart.app {pa q : BitVec 64} {p : BlockShape} {es : List (Option ProjTableH)} {ws : List (BitVec 64)}
    (h : TQPart pa p es q ws) (more : List (BitVec 64)) : TQPart pa p es q (ws ++ more) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by rw [List.length_append]; lia, by rw [getD_append_left (by lia)]; exact h3, fun i hi' => ?_⟩
  exact TQEntry.agree (h4 i hi') (by lia) (by rw [List.length_append]; lia) fun j hj _ => getD_append_left hj

/-- A member without a table: its word is `0`. -/
theorem TQPart.push_none {pa q : BitVec 64} {p : BlockShape} {es : List (Option ProjTableH)}
    {ws : List (BitVec 64)} (h : TQPart pa p es q ws) (hi : es.length < p.members.length)
    (hz : ws.getD (1 + es.length) 0#64 = 0#64) : TQPart pa p (es ++ [none]) q ws := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [List.length_append, List.length_singleton]; lia, h2, h3, fun i hi' => ?_⟩
  rw [List.length_append, List.length_singleton] at hi'
  rcases Nat.lt_or_ge i es.length with hlt | hge
  · rw [List.getElem_append_left hlt]; exact h4 i hlt
  · have e : i = es.length := by lia
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hz

/-- A member with a table: its word is the table's address, the table's words after the old words. -/
theorem TQPart.push_some {pa q : BitVec 64} {p : BlockShape} {es : List (Option ProjTableH)}
    {ws tw more : List (BitVec 64)} (h : TQPart pa p es q ws) (hi : es.length < p.members.length)
    (t : ProjTableH) (hn : t.structName = (p.members.getD es.length default).declared.name)
    (hl : t.levelParams = p.lps) (hp : t.numParams = p.nP) (htw : tw.length = tabWords t.numFields)
    (htab : TabAt t tw) :
    TQPart pa p (es ++ [some t]) q
      ((ws.set (1 + es.length) (q + BitVec.ofNat 64 (8 * ws.length))) ++ tw ++ more) := by
  have hs := h.set hi (q + BitVec.ofNat 64 (8 * ws.length))
  have ha := (hs.app tw).app more
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨-, hk, -, -⟩ := h
  refine ⟨by rw [List.length_append, List.length_singleton]; lia, h2, h3, fun i hi' => ?_⟩
  rw [List.length_append, List.length_singleton] at hi'
  rcases Nat.lt_or_ge i es.length with hlt | hge
  · rw [List.getElem_append_left hlt]; exact h4 i hlt
  · have e : i = es.length := by lia
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have hlen : (ws.set (1 + es.length) (q + BitVec.ofNat 64 (8 * ws.length))).length = ws.length :=
      List.length_set
    refine ⟨hn, hl, hp, ws.length, ?_, by lia, ?_, ?_⟩
    · rw [getD_append_left (by rw [List.length_append, hlen]; lia), getD_append_left (by rw [hlen]; lia),
        List.getD_eq_getElem?_getD, List.getElem?_set_self (by lia)]
      rfl
    · simp only [List.length_append, hlen, htw]; lia
    · rw [List.append_assoc, List.drop_left' hlen, List.take_left' htw]
      exact htab

theorem TQPart.done {pa q : BitVec 64} {p : BlockShape} {es : List (Option ProjTableH)} {ws : List (BitVec 64)}
    (h : TQPart pa p es q ws) (hk : es.length = p.members.length) (hb : q.toNat + 8 * ws.length ≤ 2 ^ 64) :
    TQAt pa p (es.filterMap id) q ws :=
  ⟨es, hk, rfl, h.2.1, hb, h.2.2.1, h.2.2.2⟩

/-! ## The stack frame: four pushes and a slot -/

theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- The frame at the loop's `rsp` `r` (the entry's `r + 40`). -/
theorem frame5s {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : r + 40#64 - 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 40#64 - 32#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 40#64 - 24#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 40#64 - 16#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 - 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-! ## Bits -/

theorem and2048_eq_zero (x : BitVec 32) : (x &&& 2048#32 == 0#32) = !(x.getLsbD 11) := by
  have e : (2048#32 : BitVec 32) = BitVec.twoPow 32 11 := by decide
  rw [e, BitVec.and_twoPow]
  by_cases h : x.getLsbD 11 = true
  · rw [if_pos h, h]; decide
  · rw [if_neg h]; rw [Bool.not_eq_true] at h; rw [h]; decide

theorem getLsbD_setWidth32 (r : BitVec 64) : (BitVec.setWidth 32 r).getLsbD 11 = r.getLsbD 11 := by
  simp [BitVec.getLsbD_setWidth]

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables
