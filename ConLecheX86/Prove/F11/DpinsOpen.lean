import ConLecheX86.Prove.F11.DpinsSpec
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.LendContract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11

/-- The owned u32 list. -/
abbrev W32 (a : BitVec 64) (vs : List (BitVec 32)) : SepProp := ConLecheX86.Prove.Store.pointsToWords32 a vs

/-! ## The opened read-only views -/

/-- The words under the views' existentials. -/
structure W where
  mw : List (BitVec 64)
  cw : List (BitVec 64)
  rw : List (BitVec 64)
  vl : List (BitVec 32)
  bb : BitVec 64
  bw : List (BitVec 64)
  btop : Nat
  bo : Nat

/-- What the views say of the words. -/
def W.ok (a : PinsA) (w : W) : Prop :=
  a.hdr.length = shWords ∧ ShK a.p a.hdr ∧ ShNC a.p a.hdr ∧ ShNR a.p a.hdr ∧ ShElim a.p a.hdr ∧ ShLarge a.p a.hdr ∧
  MsNames a.p w.mw ∧ CsRep a.p.allCtors w.cw ∧ RsName a.p w.rw ∧ RsTgt a.p w.rw ∧
  w.vl.map BitVec.toNat = a.p.lps ∧ a.p.lps.length < 2 ^ 32 ∧
  shBlock a.hdr = w.bb + BitVec.ofNat 64 (8 * w.bo) ∧ BlockAt w.bw w.btop w.bo a.block ∧ w.btop ≤ w.bw.length ∧
  w.bb.toNat + 8 * w.bw.length < 2 ^ 64

def csLpsRO (_ : List (BitVec 64)) (_ : List (CValH × Nat)) : SepProp := emp

variable [XHost]

/-- The access facts of the views. -/
def W.acc (a : PinsA) (w : W) : Prop :=
  RdOK a.pa (8 * shWords) ∧ RdOK (shMembers a.hdr) (8 * w.mw.length) ∧ RdOK (shCtors a.hdr) (8 * w.cw.length) ∧
  RdOK (shRecs a.hdr) (8 * w.rw.length) ∧ RdOK (shLps a.hdr) (4 * (a.p.lps.length + 1)) ∧
  RdOK w.bb (8 * w.bw.length)

/-- The views' cells, opened. -/
def W.cells (a : PinsA) (w : W) : SepProp :=
  (a.pa ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* w.mw) ∗
    ((shCtors a.hdr ↦₆₄ᵣ* w.cw) ∗ csLpsRO w.cw a.p.allCtors) ∗
    ((shRecs a.hdr ↦₆₄ᵣ* w.rw) ∗ rsLpsRO w.rw a.p.recs) ∗
    (shLps a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.p.lps.length :: w.vl)) ∗ (w.bb ↦₆₄ᵣ* w.bw)

theorem pinsCells_open (a : PinsA) : pinsCells a ⊢ ∃∗ w : W, ⌜W.ok a w ∧ W.acc a w⌝ ∗ W.cells a w := by
  intro h hh
  obtain ⟨h1, r1, d1, rfl, hS, hr1⟩ := hh
  obtain ⟨h2, r2, d2, rfl, ⟨mw, hM⟩, hr2⟩ := hr1
  obtain ⟨h3, r3, d3, rfl, ⟨cw, hC⟩, hr3⟩ := hr2
  obtain ⟨h4, r4, d4, rfl, ⟨rw, hR⟩, hr4⟩ := hr3
  obtain ⟨h5, h6, d5, rfl, ⟨vs, hL⟩, ⟨bb, bw, top, o, hB⟩⟩ := hr4
  simp only [ShapeRO] at hS
  dsimp only at hM hC hR hL hB
  rw [pure_sepConj] at hS hM hC hR hL hB
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7⟩, c1⟩ := hS
  obtain ⟨⟨m1, m2⟩, c2⟩ := hM
  obtain ⟨⟨k1, -, k2⟩, c3⟩ := hC
  obtain ⟨⟨q1, q2, q3⟩, c4⟩ := hR
  obtain ⟨⟨l1, l2, l3⟩, c5⟩ := hL
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, c6⟩ := hB
  refine ⟨⟨mw, cw, rw, vs, bb, bw, top, o⟩, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨⟨s1, s2, s3, s4, s5, s6, m1, k1, q1, q2, l1, l2, b1, b2, b3, b4⟩, ⟨s7, m2, k2, q3, l3, b5⟩⟩,
    ⟨h1, _, d1, rfl, c1, ⟨h2, _, d2, rfl, c2, ⟨h3, _, d3, rfl, (by simp only [csLpsRO, sepConj_emp]; exact c3), ⟨h4, _, d4, rfl, c4, ⟨h5, h6, d5, rfl, c5, c6⟩⟩⟩⟩⟩⟩

theorem pinsCells_close (a : PinsA) (w : W) (hok : W.ok a w) (hacc : W.acc a w) :
    W.cells a w ⊢ pinsCells a := by
  intro h hh
  obtain ⟨s1, s2, s3, s4, s5, s6, m1, k1, q1, q2, l1, l2, b1, b2, b3, b4⟩ := hok
  obtain ⟨s7, m2, k2, q3, l3, b5⟩ := hacc
  obtain ⟨h1, r1, d1, rfl, c1, h2, r2, d2, rfl, c2, h3, r3, d3, rfl, c3, h4, r4, d4, rfl, c4, h5, h6, d5, rfl,
    c5, c6⟩ := hh
  refine ⟨h1, _, d1, rfl, ?_, h2, _, d2, rfl, ⟨w.mw, ?_⟩, h3, _, d3, rfl, ⟨w.cw, ?_⟩, h4, _, d4, rfl, ⟨w.rw, ?_⟩,
    h5, h6, d5, rfl, ⟨w.vl, ?_⟩, ⟨w.bb, w.bw, w.btop, w.bo, ?_⟩⟩
  · simp only [ShapeRO]; rw [pure_sepConj]; exact ⟨⟨s1, s2, s3, s4, s5, s6, s7⟩, c1⟩
  · dsimp only; rw [pure_sepConj]; exact ⟨⟨m1, m2⟩, c2⟩
  · dsimp only; rw [pure_sepConj]
    exact ⟨⟨k1, fun _ _ => trivial, k2⟩, by simpa only [csLpsRO, sepConj_emp] using c3⟩
  · dsimp only; rw [pure_sepConj]; exact ⟨⟨q1, q2, q3⟩, c4⟩
  · dsimp only; rw [pure_sepConj]; exact ⟨⟨l1, l2, l3⟩, c5⟩
  · dsimp only; rw [pure_sepConj]; exact ⟨⟨b1, b2, b3, b4, b5⟩, c6⟩

/-! ## Read-only extraction -/

/-- **A read-only part is kept while a piece of it is put in front** (`Lend.dup`): from `P ∗ F` with `P`
read-only and `P ⊢ X ∗ G`, the memory holds `X ∗ (P ∗ F)`. -/
theorem sat_ro_extract {P X G F : SepProp} {m : Mem 64} (hP : ROPlain P) (hs : P ⊢ X ∗ G) (hm : m ⊨ P ∗ F) :
    m ⊨ X ∗ (P ∗ F) := by
  have h1 := Satisfies.mono (sepConj_mono_left (Lend.dup hP)) hm
  rw [sepConj_assoc] at h1
  have h2 := Satisfies.mono (sepConj_mono_left hs) h1
  rw [sepConj_assoc] at h2
  exact SepProp.Satisfies.drop_mid h2

theorem ROPlain.words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih => rw [pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem ROPlain.lpsRO (A : BitVec 64) (l : List Handle) : ROPlain (LpsRO A l) := by
  unfold LpsRO
  exact ROPlain.sepExists fun vs => (ROPlain.pure _).sepConj (ROPlain.words32RO _ _)

theorem ROPlain.rsLpsRO (rw : List (BitVec 64)) (rcs : List RecShape) : ROPlain (rsLpsRO rw rcs) := by
  fun_induction ConLecheX86.Prove.F11.Pins.rsLpsRO rw rcs with
  | case1 _ _ _ w3 _ _ rw rc rcs ih => exact (ROPlain.lpsRO _ _).sepConj ih
  | case2 => exact ROPlain.emp

theorem ROPlain.csLpsRO (cw : List (BitVec 64)) (cs : List (CValH × Nat)) : ROPlain (csLpsRO cw cs) := by
  unfold ConLecheX86.Prove.F11.Pins.csLpsRO; exact ROPlain.emp

theorem ROPlain.wcells (a : PinsA) (w : W) : ROPlain (W.cells a w) := by
  unfold W.cells
  exact (ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    (((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.csLpsRO _ _)).sepConj
    (((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.rsLpsRO _ _)).sepConj
    ((ROPlain.words32RO _ _).sepConj (ROPlain.pointsToWords64RO _ _)))))

/-- `n` consecutive words of a read-only word list, from word `j`. -/
theorem words64RO_sub (A : BitVec 64) (ws : List (BitVec 64)) (j n : Nat) (h : j + n ≤ ws.length) :
    (A ↦₆₄ᵣ* ws) ⊢ ((A + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ* ((ws.drop j).take n)) ∗ anyHeap := by
  rw [wordsRO_split A ws j, List.length_take, Nat.min_eq_left (by lia : j ≤ ws.length),
    wordsRO_split _ (ws.drop j) n, sepConj_left_comm]
  exact sepConj_mono_right (entails_anyHeap _)

/-- One word of a read-only word list. -/
theorem words64RO_one (A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : j < ws.length) :
    (A ↦₆₄ᵣ* ws) ⊢ ((A + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗ anyHeap := by
  have e : (ws.drop j).take 1 = [ws.getD j 0#64] := by
    rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have := words64RO_sub A ws j 1 (by lia)
  rw [e, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp] at this
  exact this

/-- Recursor `j`'s LPS list in the RS array's LPS lists. -/
theorem rsLps_get (rw : List (BitVec 64)) (rcs : List RecShape) (j : Nat) (hj : j < rcs.length)
    (hl : rw.length = 6 * rcs.length) :
    rsLpsRO rw rcs ⊢ LpsRO (rw.getD (6 * j + 3) 0#64) (rcs[j]).cvR.lps ∗ anyHeap := by
  induction rcs generalizing rw j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons rc rcs ih =>
    match rw, hl with
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: rw', hl =>
      have hl' : rw'.length = 6 * rcs.length := by simp only [List.length_cons, List.length] at hl ⊢; lia
      rw [rsLpsRO]
      cases j with
      | zero =>
        exact sepConj_mono_right (entails_anyHeap _)
      | succ j =>
        have hj' : j < rcs.length := by simp only [List.length_cons] at hj; lia
        have e : (w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: rw').getD (6 * (j + 1) + 3) 0#64 = rw'.getD (6 * j + 3) 0#64 := by
          rw [show 6 * (j + 1) + 3 = (6 * j + 3) + 6 by lia]; rfl
        rw [e, List.getElem_cons_succ]
        refine entails_trans (sepConj_mono_right (ih rw' j hj' hl')) ?_
        rw [sepConj_left_comm]
        exact sepConj_mono_right (entails_anyHeap _)

theorem sat_ro_get {P X F : SepProp} {m : Mem 64} (hP : ROPlain P) (hs : P ⊢ X ∗ anyHeap) (hm : m ⊨ P ∗ F) :
    m ⊨ X ∗ (P ∗ F) :=
  sat_ro_extract hP hs hm

/-! ## Owned u32 lists and the room -/

/-- Every 4-byte list is the little-endian bytes of one 32-bit word (as `bytesW_W64_surj`). -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

theorem memRegion_words32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) = ∃∗ vs : List (BitVec 32), ⌜vs.length = k⌝ ∗ W32 a vs := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    ext h
    constructor
    · intro hh
      refine ⟨[], ?_⟩
      show (⌜([] : List (BitVec 32)).length = 0⌝ ∗ W32 a []).holds h
      rw [pure_sepConj]
      exact ⟨rfl, hh⟩
    · rintro ⟨vs, hv⟩
      have hv : (⌜vs.length = 0⌝ ∗ W32 a vs).holds h := hv
      rw [pure_sepConj] at hv
      obtain ⟨hl, hv⟩ := hv
      rw [List.length_eq_zero_iff] at hl
      subst hl
      exact hv
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four,
      ih _ (by lia)]
    ext h
    constructor
    · rintro ⟨h1, h2, hd, hu, ⟨v, hv⟩, ⟨vs, hvs⟩⟩
      have hvs : (⌜vs.length = k⌝ ∗ W32 (a + BitVec.ofNat 64 4) vs).holds h2 := hvs
      rw [pure_sepConj] at hvs
      obtain ⟨hl, hw⟩ := hvs
      refine ⟨v :: vs, ?_⟩
      show (⌜(v :: vs).length = k + 1⌝ ∗ W32 a (v :: vs)).holds h
      rw [pure_sepConj]
      refine ⟨by simp [hl], ?_⟩
      show ((a ↦₃₂ v) ∗ W32 (a + 4#64) vs).holds h
      exact ⟨h1, h2, hd, hu, hv, hw⟩
    · rintro ⟨vs, hv⟩
      have hv : (⌜vs.length = k + 1⌝ ∗ W32 a vs).holds h := hv
      rw [pure_sepConj] at hv
      obtain ⟨hl, hw⟩ := hv
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        have hw : ((a ↦₃₂ v) ∗ W32 (a + BitVec.ofNat 64 4) vs).holds h := hw
        obtain ⟨h1, h2, hd, hu, hv1, hv2⟩ := hw
        refine ⟨h1, h2, hd, hu, ⟨v, hv1⟩, ⟨vs, ?_⟩⟩
        show (⌜vs.length = k⌝ ∗ W32 (a + BitVec.ofNat 64 4) vs).holds h2
        rw [pure_sepConj]
        exact ⟨by simpa using hl, hv2⟩

theorem words32_memRegion (a : BitVec 64) (vs : List (BitVec 32)) :
    W32 a vs ⊢ memRegion a (4 * vs.length) := by
  have hb : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
      W32 a vs = (a ↦ₛ vs.flatMap fun v =>
        [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]) := by
    intro a vs
    induction vs generalizing a with
    | nil => rfl
    | cons v vs ih =>
      show ((a ↦₃₂ v) ∗ W32 (a + 4#64) vs) = _
      rw [ih, pointsTo32_eq, List.flatMap_cons, pointsToBytes_append]
      rfl
  have hl : ∀ vs : List (BitVec 32), (vs.flatMap fun v =>
      [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]).length = 4 * vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; lia
  rw [hb, ← hl vs]
  exact pointsToBytes_memRegion _ _

theorem Lends.words32 (a : BitVec 64) (vs : List (BitVec 32)) : Lends (W32 a vs) (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => exact Lends.emp
  | cons v vs ih =>
    show Lends ((a ↦₃₂ v) ∗ W32 (a + 4#64) vs) ((a ↦₃₂ᵣ v) ∗ ((a + 4#64) ↦₃₂ᵣ* vs))
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih (a + 4#64))

/-- Three adjacent owned regions `[rt0, L)`, `[L, L + n)`, `[L + n, top)` are one. -/
theorem region_join3 {rt0 L top : BitVec 64} {n : Nat} (h1 : rt0.toNat ≤ L.toNat) (h2 : L.toNat + n ≤ top.toNat) :
    memRegion rt0 (L.toNat - rt0.toNat) ∗ memRegion L n ∗
        memRegion (L + BitVec.ofNat 64 n) (top.toNat - L.toNat - n) =
      memRegion rt0 (top.toNat - rt0.toNat) := by
  have ht := top.isLt
  have e1 := memRegion_split L n (top.toNat - L.toNat - n) (by lia)
  rw [show n + (top.toNat - L.toNat - n) = top.toNat - L.toNat by lia] at e1
  rw [← e1]
  have e2 := memRegion_split rt0 (L.toNat - rt0.toNat) (top.toNat - L.toNat) (by lia)
  rw [show L.toNat - rt0.toNat + (top.toNat - L.toNat) = top.toNat - rt0.toNat by lia,
    show rt0 + BitVec.ofNat 64 (L.toNat - rt0.toNat) = L by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [e2]

/-- The bytes `[rt0, top)` the function took: junk below the live list at `L`, its words `lv`, the rest of its
allocation. -/
def Lists (rt0 L : BitVec 64) (lv : List (BitVec 32)) (top : BitVec 64) : SepProp :=
  memRegion rt0 (L.toNat - rt0.toNat) ∗ W32 L lv ∗
    memRegion (L + BitVec.ofNat 64 (4 * lv.length)) (top.toNat - L.toNat - 4 * lv.length)

/-- What the lists' addresses satisfy. -/
def ListsOK (rt0 L : BitVec 64) (lv : List (BitVec 32)) (top : BitVec 64) : Prop :=
  rt0.toNat ≤ L.toNat ∧ L.toNat + 4 * lv.length ≤ top.toNat ∧ top.toNat < 2 ^ 64

/-- **A new list**: `ib_alloc`'s bytes at the old top become the live list (`k` words, contents any), the old lists
junk. -/
theorem lists_alloc {rt0 L top : BitVec 64} {lv : List (BitVec 32)} (k : Nat) (hok : ListsOK rt0 L lv top)
    (hk : top.toNat + round8 (4 * k) < 2 ^ 64) :
    Lists rt0 L lv top ∗ memRegion top (round8 (4 * k)) ⊢
      ∃∗ lv' : List (BitVec 32), ⌜lv'.length = k⌝ ∗
        Lists rt0 top lv' (top + BitVec.ofNat 64 (round8 (4 * k))) := by
  obtain ⟨h1, h2, h3⟩ := hok
  have hr : 4 * k ≤ round8 (4 * k) := by unfold round8; lia
  unfold Lists
  refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (words32_memRegion L lv)))) ?_
  rw [region_join3 h1 h2]
  have es := memRegion_split top (4 * k) (round8 (4 * k) - 4 * k) (by lia)
  rw [show 4 * k + (round8 (4 * k) - 4 * k) = round8 (4 * k) by lia, memRegion_words32 top k (by lia),
    sepExists_sepConj_left] at es
  rw [es, sepConj_sepExists]
  refine sepExists_elim fun lv' => ?_
  refine entails_trans ?_ (sepExists_intro lv')
  intro h hh
  obtain ⟨ha, hb, hd, hu, hA, hB⟩ := hh
  have hB : (⌜lv'.length = k⌝ ∗ (W32 top lv' ∗
      memRegion (top + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k))).holds hb := by
    have := hB
    rw [sepConj_assoc] at this
    exact this
  rw [pure_sepConj] at hB
  obtain ⟨hl, hB⟩ := hB
  show (⌜lv'.length = k⌝ ∗ (memRegion rt0 (top.toNat - rt0.toNat) ∗ W32 top lv' ∗
      memRegion (top + BitVec.ofNat 64 (4 * lv'.length))
        ((top + BitVec.ofNat 64 (round8 (4 * k))).toNat - top.toNat - 4 * lv'.length))).holds h
  rw [pure_sepConj]
  refine ⟨hl, ?_⟩
  have et : (top + BitVec.ofNat 64 (round8 (4 * k))).toNat - top.toNat - 4 * lv'.length =
      round8 (4 * k) - 4 * k := by
    rw [hl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : round8 (4 * k) < 2 ^ 64),
      Nat.mod_eq_of_lt hk]
    lia
  rw [et, hl]
  exact ⟨ha, hb, hd, hu, hA, hB⟩

/-- **The lists given back**: the bytes `[rt0, top)` as one region. -/
theorem lists_close {rt0 L top : BitVec 64} {lv : List (BitVec 32)} (hok : ListsOK rt0 L lv top) :
    Lists rt0 L lv top ⊢ memRegion rt0 (top.toNat - rt0.toNat) := by
  obtain ⟨h1, h2, _⟩ := hok
  unfold Lists
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (words32_memRegion L lv))) ?_
  rw [region_join3 h1 h2]
  exact entails_refl _

/-- **The room given back** at the entry top: the lists and the free bytes are the room's free bytes from `rt0`. -/
theorem room_back {rt0 top lim : BitVec 64} (h1 : rt0.toNat ≤ top.toNat) (h2 : top.toNat ≤ lim.toNat) :
    memRegion rt0 (top.toNat - rt0.toNat) ∗ memRegion top (lim.toNat - top.toNat) =
      memRegion rt0 (lim.toNat - rt0.toNat) := by
  have hl := lim.isLt
  have e := memRegion_split rt0 (top.toNat - rt0.toNat) (lim.toNat - top.toNat) (by lia)
  rw [show top.toNat - rt0.toNat + (lim.toNat - top.toNat) = lim.toNat - rt0.toNat by lia,
    show rt0 + BitVec.ofNat 64 (top.toNat - rt0.toNat) = top by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e
  exact e.symm

end ConLecheX86.Prove.F11.Pins
