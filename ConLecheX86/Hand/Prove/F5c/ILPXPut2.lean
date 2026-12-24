import ConLecheX86.Prove.F5c.ILPGoOut
import X86WP.Heap.Words
import X86WP.Heap.Store
import ConLecheX86.Hand.Lx.Image

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Put2

/-- The table's words after the text's write of slot `j`: TAG, and word 1 = `(R << 32) | KS`. -/
def lxPutW2 (ws : List (BitVec 64)) (j : Nat) (tag : BitVec 64) (ks r : BitVec 32) : List (BitVec 64) :=
  (ws.set (2 * j) tag).set (2 * j + 1) (BitVec.ofNat 64 (2 ^ 32 * r.toNat + ks.toNat))

theorem length_lxPutW2 (ws : List (BitVec 64)) (j : Nat) (tag : BitVec 64) (ks r : BitVec 32) :
    (lxPutW2 ws j tag ks r).length = ws.length := by
  simp only [lxPutW2, List.length_set]

/-- The write leaves the other slots. -/
theorem lxW_put2_ne {ws : List (BitVec 64)} {i j k : Nat} (hij : i ≠ j) (hk : k < 2) (tag : BitVec 64)
    (ks r : BitVec 32) : lxW (lxPutW2 ws j tag ks r) i k = lxW ws i k := by
  unfold lxW lxPutW2
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

theorem lxTag_put2 {ws : List (BitVec 64)} {j : Nat} (hj : 2 * j + 1 < ws.length) (tag : BitVec 64)
    (ks r : BitVec 32) : lxTag (lxPutW2 ws j tag ks r) j = tag := by
  unfold lxTag lxW lxPutW2
  simp only [List.getD_eq_getElem?_getD, Nat.add_zero]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  rfl

theorem lxW1_put2 {ws : List (BitVec 64)} {j : Nat} (hj : 2 * j + 1 < ws.length) (tag : BitVec 64)
    (ks r : BitVec 32) : lxW (lxPutW2 ws j tag ks r) j 1 = BitVec.ofNat 64 (2 ^ 32 * r.toNat + ks.toNat) := by
  unfold lxW lxPutW2
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
  rfl

theorem lxKS_put2 {ws : List (BitVec 64)} {j : Nat} (hj : 2 * j + 1 < ws.length) (tag : BitVec 64)
    (ks r : BitVec 32) : lxKS (lxPutW2 ws j tag ks r) j = ks := by
  unfold lxKS
  rw [lxW1_put2 hj]
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  have := ks.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem lxR_put2 {ws : List (BitVec 64)} {j : Nat} (hj : 2 * j + 1 < ws.length) (tag : BitVec 64)
    (ks r : BitVec 32) : lxR (lxPutW2 ws j tag ks r) j = r := by
  unfold lxR
  rw [lxW1_put2 hj]
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  have := ks.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-! ## The slot's loads -/

/-- The 8-byte load of TAG (`0(%rcx)`) of slot `j`. -/
theorem rdTag2 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W64 (lxTag ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W64) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show 16 * j / 8 = 2 * j + 0 by omega, show 8 * (16 * j % 8) = 0 by omega, BitVec.ushiftRight_zero] at hr
  exact hr

/-- The 4-byte load of KS (`8(%rcx)`) of slot `j`. -/
theorem rdKS2 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j + 8) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (lxKS ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W32) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show (16 * j + 8) / 8 = 2 * j + 1 by omega, show 8 * ((16 * j + 8) % 8) = 0 by omega,
    BitVec.ushiftRight_zero] at hr
  exact hr

/-- The 4-byte load of R (`12(%rcx)`) of slot `j`. -/
theorem rdR2 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j + 12) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (lxR ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W32) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show (16 * j + 12) / 8 = 2 * j + 1 by omega, show 8 * ((16 * j + 12) % 8) = 32 by omega] at hr
  exact hr

/-! ## The slot as three cells -/

/-- The table's words outside slot `j`. -/
def LxRest2 (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) : SepProp :=
  (a ↦₆₄* ws.take (2 * j)) ∗ ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2))

/-- **Slot `j` of the table at the address `A = a + 16 j`**: TAG, KS, R, the rest. -/
theorem lxslot2_cells (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = ((A ↦₆₄ lxTag ws j) ∗ (((A + 8#64) ↦₃₂ lxKS ws j) ∗ (((A + 12#64) ↦₃₂ lxR ws j) ∗
      LxRest2 a ws j))) := by
  subst hA
  rw [X86WP.Heap.WordList.words_cell a ws (2 * j) (by omega), show 8 * (2 * j) = 16 * j by omega,
    ConLecheX86.Prove.F5c.ILPGo.Out.drop_getD (by omega), pointsToWords64_cons,
    pointsTo64_halves (a + BitVec.ofNat 64 (16 * j) + 8#64)]
  have e12 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 4#64 = a + BitVec.ofNat 64 (16 * j) + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 8#64 = a + BitVec.ofNat 64 (16 * j) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e12, e16, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
  simp only [lxTag, lxKS, lxR, lxW, Nat.add_zero, LxRest2]
  rw [ConLecheX86.Prove.F5c.ILPGo.Out.hi32_eq, ConLecheX86.Prove.F5c.ILPGo.Out.lo32_eq]
  simp only [sepConj_assoc]
  congr 1
  rw [sepConj_left_comm (a ↦₆₄* ws.take (2 * j))]; congr 1
  rw [sepConj_left_comm (a ↦₆₄* ws.take (2 * j))]

theorem lxRest2_put (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (tag : BitVec 64) (ks r : BitVec 32) :
    LxRest2 a (lxPutW2 ws j tag ks r) j = LxRest2 a ws j := by
  unfold LxRest2 lxPutW2
  rw [ConLecheX86.Prove.F5c.ILPGo.Out.take_set_ge _ (by omega),
    ConLecheX86.Prove.F5c.ILPGo.Out.take_set_ge _ (by omega),
    ConLecheX86.Prove.F5c.ILPGo.Out.drop_set_lt _ (by omega),
    ConLecheX86.Prove.F5c.ILPGo.Out.drop_set_lt _ (by omega)]

/-- **The slot's cells after the three stores are the table after `lxPutW2`.** -/
theorem lxslot2_join (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) (tag : BitVec 64) (ks r : BitVec 32) :
    ((A ↦₆₄ tag) ∗ (((A + 8#64) ↦₃₂ ks) ∗ (((A + 12#64) ↦₃₂ r) ∗ LxRest2 a ws j))) =
      (a ↦₆₄* lxPutW2 ws j tag ks r) := by
  have hl : 2 * j + 1 < (lxPutW2 ws j tag ks r).length := by rw [length_lxPutW2]; exact hj
  rw [lxslot2_cells a A _ j hA hl, lxRest2_put, lxTag_put2 hj, lxKS_put2 hj, lxR_put2 hj]

/-- A record at the cell `pa` under the bump of a well-formed pool: `4 pa` is below `2^32`. -/
theorem pa_lt_of_rec {pb : BitVec 64} {pws : List (BitVec 64)} {pa : Nat} (hpool : PoolOK pb pws)
    (hrec : RecOK pb pws (bumpOf pws) (4 * (pa - 1))) : 4 * pa < 2 ^ 32 := by
  obtain ⟨-, hb, -⟩ := hpool
  obtain ⟨-, -, hle, -⟩ := hrec
  have e : poolLimit = 16711680 := rfl
  rcases hb with hb | ⟨-, hb, -⟩ <;> omega

/-- A record at the cell `pa`: the low half of its names' address `pb + 4 pa` is not 0. -/
theorem ks_ne_of_rec {pb : BitVec 64} {pws : List (BitVec 64)} {b pa : Nat} (hpa1 : 1 ≤ pa)
    (hrec : RecOK pb pws b (4 * (pa - 1))) : (pb + BitVec.ofNat 64 (4 * pa)).setWidth 32 ≠ 0#32 := by
  have h := hrec.2.2.2
  rwa [show 4 * (pa - 1) + 4 = 4 * pa by omega] at h

theorem recN_cell (pws : List (BitVec 64)) (pa : Nat) :
    recN pws (4 * (pa - 1)) = u32Of pws (pa - 1) := by
  unfold recN
  rw [show 4 * (pa - 1) / 4 = pa - 1 by omega]

/-! ## The image and the shape after the write -/

/-- **LX's image after the text's write is the model's `lxPut`**: at the slot of `h` under the walk's key
`keyAt pws us n pa`, with TAG the key word `keyW us n XOR h`, KS the low half of the names' pool address
`pb + 4 pa`, R = `r`. -/
theorem lxImg_put2 {pb : BitVec 64} {tws pws : List (BitVec 64)} {us n pa h : Nat}
    (hl : tws.length = lxTblWordsN) (hus : us < 2 ^ 32) (hn : n < 2 ^ 32) (hh : h < 2 ^ 32)
    (hpa : 4 * pa < 2 ^ 32) (hks0 : (pb + BitVec.ofNat 64 (4 * pa)).setWidth 32 ≠ 0#32)
    (hN : u32Of pws (pa - 1) = n) (r : BitVec 32) :
    lxImg pb (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) pws =
      lxPut (slOf (keyAt pws us n pa)) (keyAt pws us n pa) (lxImg pb tws pws) h r.toNat := by
  have hj : slOf (keyAt pws us n pa) h < 2 ^ 20 := Nat.mod_lt _ (by decide)
  have hj1 : 2 * slOf (keyAt pws us n pa) h + 1 < tws.length := by rw [hl, show lxTblWordsN = 2097152 from rfl]; omega
  funext i
  unfold lxPut
  split
  · rename_i hi
    subst hi
    have hT := lxTag_put2 hj1 (keyW us n ^^^ BitVec.ofNat 64 h) ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r
    have hK := lxKS_put2 hj1 (keyW us n ^^^ BitVec.ofNat 64 h) ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r
    have hR := lxR_put2 hj1 (keyW us n ^^^ BitVec.ofNat 64 h) ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r
    have hp := ConLecheX86.Hand.Lx.slotPa_of_KS hK hpa
    have hNn : slotN pb (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) pws (slOf (keyAt pws us n pa) h) = n := by
      unfold slotN; rw [hp, hN]
    unfold lxImg slotImg
    rw [if_neg (by rw [hK]; exact hks0), hNn, hp, hT, hR, ConLecheX86.Hand.Lx.tag_lo hus hn hh,
      ConLecheX86.Hand.Lx.tag_hi hus hn hh, Nat.xor_comm n h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rfl
  · rename_i hi
    have e : ∀ k, k < 2 → lxW (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) i k = lxW tws i k :=
      fun k hk => lxW_put2_ne hi hk _ _ _
    unfold lxImg slotImg slotN slotPa lxTag lxKS lxR
    rw [e 0 (by omega), e 1 (by omega)]

/-- **The table's shape after the text's write** (the walk's pairs: a record at the pool's cell `pa ≥ 1` of
count `n ≥ 1`, the levels' node `us ≠ 0` a level list of the store of at least `n` levels). -/
theorem LxShape.put2 {st : Store} {pb : BitVec 64} {tws pws : List (BitVec 64)} {us n pa h : Nat}
    {hs : List Handle} (hsh : LxShape st pb tws pws) (hus : us < 2 ^ 32) (hus0 : us ≠ 0) (hn : n < 2 ^ 32)
    (hn1 : 1 ≤ n) (hh : h < 2 ^ 32) (hpa : 4 * pa < 2 ^ 32) (hpa1 : 1 ≤ pa)
    (hrec : RecOK pb pws (bumpOf pws) (4 * (pa - 1))) (hN : u32Of pws (pa - 1) = n)
    (hv : st.viewLs? us = some hs) (hnv : n ≤ hs.length) (r : BitVec 32) :
    LxShape st pb (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
      ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) pws := by
  obtain ⟨hlen, hall⟩ := hsh
  have hj : slOf (keyAt pws us n pa) h < 2 ^ 20 := Nat.mod_lt _ (by decide)
  have hj1 : 2 * slOf (keyAt pws us n pa) h + 1 < tws.length := by rw [hlen, show lxTblWordsN = 2097152 from rfl]; omega
  refine ⟨by rw [length_lxPutW2]; exact hlen, fun i hi => ?_⟩
  by_cases hij : i = slOf (keyAt pws us n pa) h
  · subst hij
    intro _
    have hT := lxTag_put2 hj1 (keyW us n ^^^ BitVec.ofNat 64 h) ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r
    have hK := lxKS_put2 hj1 (keyW us n ^^^ BitVec.ofNat 64 h) ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r
    have hp := ConLecheX86.Hand.Lx.slotPa_of_KS hK hpa
    have hNn : slotN pb (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) pws (slOf (keyAt pws us n pa) h) = n := by
      unfold slotN; rw [hp, hN]
    dsimp only
    rw [hNn, hp, hT, hK, ConLecheX86.Hand.Lx.ks_sub_toNat pb hpa, ConLecheX86.Hand.Lx.tag_lo hus hn hh,
      ConLecheX86.Hand.Lx.tag_hi hus hn hh, Nat.xor_comm n h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact ⟨by omega, hpa1, hrec, hn1, hus0, rfl, hs, hv, hnv⟩
  · intro hz
    have e : ∀ k, k < 2 → lxW (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) i k = lxW tws i k :=
      fun k hk => lxW_put2_ne hij hk _ _ _
    have h0 : lxTag (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) i = lxTag tws i := e 0 (by omega)
    have h1 : lxKS (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) i = lxKS tws i := by
      unfold lxKS; rw [e 1 (by omega)]
    have hpi : slotPa pb (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) i = slotPa pb tws i := by
      unfold slotPa; rw [h1]
    have hni : slotN pb (lxPutW2 tws (slOf (keyAt pws us n pa) h) (keyW us n ^^^ BitVec.ofNat 64 h)
        ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) r) pws i = slotN pb tws pws i := by
      unfold slotN; rw [hpi]
    rw [h1] at hz
    have := hall i hi hz
    dsimp only at this ⊢
    rw [hni, hpi, h0, h1]
    exact this

end ConLecheX86.Hand.Prove.F5c.ILPX.Put2
