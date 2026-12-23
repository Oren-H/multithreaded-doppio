import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Prove.Lvl.LeqModel
import ConLecheX86.Prove.Lvl.LeqSplit
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (ocode)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.Hand.Prove.Lvl.LeqLlq

/-- The answer table's base, from the state block `S` (`r14`): `S + 520093696` (W_LLQ). -/
abbrev llqBase (S : BitVec 64) : BitVec 64 := S + 520093696#64

/-- The low half of a word. -/
abbrev lo32w (w : BitVec 64) : BitVec 32 := BitVec.setWidth 32 w

/-- The high half of a word. -/
abbrev hi32w (w : BitVec 64) : BitVec 32 := BitVec.setWidth 32 (w >>> 32)

/-- **A slot's promise**: a slot with words `w0` (key), `w1` (`diff`), `w2` (fuel, code) and `w0 ≠ 0` answers
`leqCoreLHF2` at its key from every model state with the store `st` whose lsimp the image `img` stands for, with
that state unchanged, the code the high half of `w2`. -/
def SlotTrue (st : Store) (img : StoreImg2) (w0 w1 w2 : BitVec 64) : Prop :=
  w0 ≠ 0#64 → ∀ σ : RState, σ.store = st → LsRel σ img.us →
    ∃ v, leqCoreLHF2 (lo32w w2).toNat (lo32w w0).toNat (hi32w w0).toNat w1.toInt σ = .ok (v, σ) ∧
      ocode v = (hi32w w2).toNat

variable [XHost]

/-- **The answer table inside the other tables.** -/
class HasLlq (V : Tables2) where
  /-- The table's words in an image of the other tables. -/
  q : V.Img → List (BitVec 64)
  /-- The image with the table's words replaced. -/
  setq : V.Img → List (BitVec 64) → V.Img
  /-- The cells besides the table. -/
  rest : BitVec 64 → V.Img → SepProp
  cells : ∀ S vi, V.cells S vi = rest S vi ∗ (llqBase S ↦₆₄* q vi)
  cells_set : ∀ S vi q', V.cells S (setq vi q') = rest S vi ∗ (llqBase S ↦₆₄* q')
  len : ∀ {st img vi}, V.ok st img vi → (q vi).length = 2 ^ 21
  rd : ∀ {S vi}, V.acc S vi → RdOK (llqBase S) 16777216
  wr : ∀ {S vi}, V.acc S vi → WrOK (llqBase S) 16777216
  acc_set : ∀ {S vi q'}, V.acc S vi → V.acc S (setq vi q')
  hit : ∀ {st img vi i}, V.ok st img vi → i < 2 ^ 19 →
    SlotTrue st img ((q vi).getD (4 * i) 0#64) ((q vi).getD (4 * i + 1) 0#64) ((q vi).getD (4 * i + 2) 0#64)
  write : ∀ {st img vi i} {q' : List (BitVec 64)}, V.ok st img vi → i < 2 ^ 19 →
    q'.length = (q vi).length → (∀ j, j / 4 ≠ i → q'.getD j 0#64 = (q vi).getD j 0#64) →
    SlotTrue st img (q'.getD (4 * i) 0#64) (q'.getD (4 * i + 1) 0#64) (q'.getD (4 * i + 2) 0#64) →
    V.ok st img (setq vi q')
  /-- A run of `leqCoreLHF2` from a state with a `WF` store and an lsimp relation, read again from a state with its end's store and lsimp, answers the
  same and changes nothing. -/
  replay : ∀ {f l r : Nat} {d : Int} {σ0 σ1 σ : RState} {v : Option Bool} {us0 : List (BitVec 32)} {img : StoreImg2},
    leqCoreLHF2 f l r d σ0 = .ok (v, σ1) → σ0.store.WF → LsRel σ0 us0 → StoreImgOK2 σ1.store img → LsRel σ1 img.us →
    σ.store = σ1.store → LsRel σ img.us → leqCoreLHF2 f l r d σ = .ok (v, σ)

omit [XHost] in
/-- A level post with the other tables' image replaced, their predicate and access facts given. -/
theorem LPost.with_vi {V : Tables2} {S : BitVec 64} {σ σ' : RState} {img img' : StoreImg2} {vi vi' : V.Img}
    (h : LPost V S σ σ' img img' vi) (hv : V.ok σ'.store img' vi') (ha : V.acc S vi') :
    LPost V S σ σ' img img' vi' :=
  { h with tabs := hv, tacc := ha }

/-! ## The slot's offset -/

omit [XHost] in
/-- The slot's offset `(X >> 40) & -32` is a multiple of 32 below `2^24`: a slot of the table. -/
theorem slot_off (X : BitVec 64) :
    ((X >>> 40) &&& 18446744073709551584#64).toNat % 32 = 0 ∧
      ((X >>> 40) &&& 18446744073709551584#64).toNat < 2 ^ 24 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have hX := X.isLt
  have h1 : X.toNat >>> 40 < 2 ^ 24 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨?_, Nat.lt_of_le_of_lt Nat.and_le_left h1⟩
  have e : (18446744073709551584#64).toNat = 18446744073709551584 := rfl
  rw [e, show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
  have : (18446744073709551584 : Nat) &&& (2 ^ 5 - 1) = 0 := by decide
  rw [this, Nat.and_zero]

/-! ## The frame of 88 bytes -/

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k)

omit [XHost] in
set_option maxHeartbeats 2000000 in
/-- The function's frame at the top of the stack area: four saved words, the four key words, 24 bytes of locals. -/
theorem split88 {lo T : BitVec 64} (h : lo.toNat + 88 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗ memRegion (T - 48#64) 8 ∗
      memRegion (T - 56#64) 8 ∗ memRegion (T - 64#64) 8 ∗ memRegion (T - 88#64) 24 ∗
      memRegion lo ((T - 88#64).toNat - lo.toNat) := by
  have e8 : (T - 8#64).toNat = T.toNat - 8 := toNat_sub_k (by omega)
  have e16 : (T - 16#64).toNat = T.toNat - 16 := toNat_sub_k (by omega)
  have e24 : (T - 24#64).toNat = T.toNat - 24 := toNat_sub_k (by omega)
  have e32 : (T - 32#64).toNat = T.toNat - 32 := toNat_sub_k (by omega)
  have e40 : (T - 40#64).toNat = T.toNat - 40 := toNat_sub_k (by omega)
  have e48 : (T - 48#64).toNat = T.toNat - 48 := toNat_sub_k (by omega)
  have e56 : (T - 56#64).toNat = T.toNat - 56 := toNat_sub_k (by omega)
  have e64 : (T - 64#64).toNat = T.toNat - 64 := toNat_sub_k (by omega)
  have e88 : (T - 88#64).toNat = T.toNat - 88 := toNat_sub_k (by omega)
  rw [msplit (a := T - 8#64) (n := 8) (m := (T - 8#64).toNat - lo.toNat) (by omega) e8 (by omega),
    msplit (r := T - 8#64) (a := T - 16#64) (n := 8) (m := (T - 16#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 16#64) (a := T - 24#64) (n := 8) (m := (T - 24#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 24#64) (a := T - 32#64) (n := 8) (m := (T - 32#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 32#64) (a := T - 40#64) (n := 8) (m := (T - 40#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 40#64) (a := T - 48#64) (n := 8) (m := (T - 48#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 48#64) (a := T - 56#64) (n := 8) (m := (T - 56#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 56#64) (a := T - 64#64) (n := 8) (m := (T - 64#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 64#64) (a := T - 88#64) (n := 24) (m := (T - 88#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega)]

omit [XHost] in
set_option maxHeartbeats 2000000 in
/-- The frame of 88 bytes below `r + 88`, given back as the stack area. -/
theorem frame88 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ (r + 88#64).toNat) (hr : r.toNat + 88 < 2 ^ 64) :
    memRegion lo ((r + 88#64).toNat - lo.toNat) = memRegion (r + 80#64) 8 ∗ memRegion (r + 72#64) 8 ∗
      memRegion (r + 64#64) 8 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 48#64) 8 ∗ memRegion (r + 40#64) 8 ∗
      memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion r 24 ∗
      memRegion lo (r.toNat - lo.toNat) := by
  have e88 : (r + 88#64).toNat = r.toNat + 88 := toNat_add_k hr
  have e80 : (r + 80#64).toNat = r.toNat + 80 := toNat_add_k (by omega)
  have e72 : (r + 72#64).toNat = r.toNat + 72 := toNat_add_k (by omega)
  have e64 : (r + 64#64).toNat = r.toNat + 64 := toNat_add_k (by omega)
  have e56 : (r + 56#64).toNat = r.toNat + 56 := toNat_add_k (by omega)
  have e48 : (r + 48#64).toNat = r.toNat + 48 := toNat_add_k (by omega)
  have e40 : (r + 40#64).toNat = r.toNat + 40 := toNat_add_k (by omega)
  have e32 : (r + 32#64).toNat = r.toNat + 32 := toNat_add_k (by omega)
  have e24 : (r + 24#64).toNat = r.toNat + 24 := toNat_add_k (by omega)
  rw [msplit (a := r + 80#64) (n := 8) (m := (r + 80#64).toNat - lo.toNat) (by omega) (by omega) (by omega),
    msplit (r := r + 80#64) (a := r + 72#64) (n := 8) (m := (r + 72#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 72#64) (a := r + 64#64) (n := 8) (m := (r + 64#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 64#64) (a := r + 56#64) (n := 8) (m := (r + 56#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 56#64) (a := r + 48#64) (n := 8) (m := (r + 48#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 48#64) (a := r + 40#64) (n := 8) (m := (r + 40#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 40#64) (a := r + 32#64) (n := 8) (m := (r + 32#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 32#64) (a := r + 24#64) (n := 8) (m := (r + 24#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 24#64) (a := r) (n := 24) (m := r.toNat - lo.toNat) (by omega) (by omega) (by omega)]

end ConLecheX86.Hand.Prove.Lvl.LeqLlq
