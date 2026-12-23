import ConLecheX86.Prove.F1.PiObjPure

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

/-! ## The frame -/

theorem addr_sub (q : BitVec 64) (a b : Nat) :
    q - BitVec.ofNat 64 a - BitVec.ofNat 64 b = q - BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Eight bytes off the top of a region whose top is `q - a`. -/
theorem split8 (q : BitVec 64) (a d : Nat) (hd : 8 ≤ d) (h : d < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 a - BitVec.ofNat 64 d) d =
      memRegion (q - BitVec.ofNat 64 (a + 8)) 8 ∗
        memRegion (q - BitVec.ofNat 64 (a + 8) - BitVec.ofNat 64 (d - 8)) (d - 8) := by
  rw [X86WP.region_top_split (r := q - BitVec.ofNat 64 a) (n := 8) hd h, addr_sub q a 8]

theorem grantO_lt (r : Nat) (q : BitVec 64) (hd : dObj r < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 (dObj r)) (dObj r) =
      memRegion (q - 8#64) 8 ∗ (memRegion (q - 16#64) 8 ∗ (memRegion (q - 24#64) 8 ∗
        (memRegion (q - 32#64) 8 ∗ (memRegion (q - 40#64) 8 ∗ (memRegion (q - 48#64) 8 ∗
        memRegion (q - 48#64 - BitVec.ofNat 64 (dIn r)) (dIn r)))))) := by
  have hdo : dObj r = 80 + 96 * r := rfl
  have e0 : q - BitVec.ofNat 64 (dObj r) = q - BitVec.ofNat 64 0 - BitVec.ofNat 64 (dObj r) := by
    rw [addr_sub, Nat.zero_add]
  rw [e0, split8 q 0 (dObj r) (by omega) hd, split8 q (0 + 8) (dObj r - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8) (dObj r - 8 - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8 + 8) (dObj r - 8 - 8 - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8 + 8 + 8) (dObj r - 8 - 8 - 8 - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8 + 8 + 8 + 8) (dObj r - 8 - 8 - 8 - 8 - 8) (by omega) (by omega),
    show dObj r - 8 - 8 - 8 - 8 - 8 - 8 = dIn r by simp only [hdo, dIn]; omega]

theorem grantNl_lt (r : Nat) (q : BitVec 64) (hd : dIn r < 2 ^ 64) :
    memRegion (q - 8#64 - BitVec.ofNat 64 (dIn r)) (dIn r) =
      memRegion (q - 8#64 - BitVec.ofNat 64 32) 32 ∗
        memRegion (q - 8#64 - BitVec.ofNat 64 32 - BitVec.ofNat 64 (96 * r)) (96 * r) := by
  have hdi : dIn r = 32 + 96 * r := rfl
  rw [X86WP.region_top_split (r := q - 8#64) (n := 32) (by omega) hd, show dIn r - 32 = 96 * r by omega]

variable [XHost]

/-- The slot's word given up as a region. -/
theorem fmem_slot (r : Nat) (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q w : BitVec 64)
    (cc : Cells) : FMem r x R ra t q (q ↦₆₄ w) cc ⊢ FMem r x R ra t q (memRegion q 8) cc := by
  unfold FMem
  exact SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))))

/-! ## The cells a store or a callee takes -/

/-- **Word `i` of kind `k`'s area** out of the cells, and back after a store. -/
theorem objCells_cell (S : BitVec 64) (k : Nat) (c : Cells) {i : Nat} (hi : i < (areaOf k c).W.length) :
    ∃ F, ObjCells S c = (((areaOf k c).b + BitVec.ofNat 64 (8 * i)) ↦₆₄ (areaOf k c).W.getD i 0#64) ∗ F ∧
      ∀ v, ObjCells S (setW k c i v) = (((areaOf k c).b + BitVec.ofNat 64 (8 * i)) ↦₆₄ v) ∗ F := by
  by_cases h4 : k = 4
  · subst h4
    have hA : areaOf 4 c = c.RA := by simp [areaOf]
    rw [hA] at hi ⊢
    refine ⟨((S + 56#64) ↦₆₄ c.slim) ∗ ((S + 64#64) ↦₆₄ c.fuel) ∗ AreaCells S 760 768 c.LA ∗
      AreaCells S 784 792 c.IA ∗ ((c.RA.b ↦₆₄* c.RA.W.take i) ∗
        ((c.RA.b + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄* c.RA.W.drop (i + 1)) ∗
        ((S + BitVec.ofNat 64 808) ↦₆₄ (c.RA.b + BitVec.ofNat 64 (8 * c.RA.n))) ∗
        ((S + BitVec.ofNat 64 816) ↦₆₄ (c.RA.b + BitVec.ofNat 64 (8 * c.RA.W.length)))), ?_, ?_⟩
    · simp only [ObjCells, AreaCells]
      rw [ConLecheX86.WordArrays.words_split c.RA.b c.RA.W i hi, ConLecheX86.WordArrays.ofNat_mul8]
      ac_rfl
    · intro v
      simp only [ObjCells, AreaCells, setW, ↓reduceIte, List.length_set]
      rw [← ConLecheX86.WordArrays.words_set c.RA.b c.RA.W i hi v, ConLecheX86.WordArrays.ofNat_mul8]
      ac_rfl
  · have hA : areaOf k c = c.IA := by simp [areaOf, h4]
    rw [hA] at hi ⊢
    refine ⟨((S + 56#64) ↦₆₄ c.slim) ∗ ((S + 64#64) ↦₆₄ c.fuel) ∗ AreaCells S 760 768 c.LA ∗
      AreaCells S 808 816 c.RA ∗ ((c.IA.b ↦₆₄* c.IA.W.take i) ∗
        ((c.IA.b + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄* c.IA.W.drop (i + 1)) ∗
        ((S + BitVec.ofNat 64 784) ↦₆₄ (c.IA.b + BitVec.ofNat 64 (8 * c.IA.n))) ∗
        ((S + BitVec.ofNat 64 792) ↦₆₄ (c.IA.b + BitVec.ofNat 64 (8 * c.IA.W.length)))), ?_, ?_⟩
    · simp only [ObjCells, AreaCells]
      rw [ConLecheX86.WordArrays.words_split c.IA.b c.IA.W i hi, ConLecheX86.WordArrays.ofNat_mul8]
      ac_rfl
    · intro v
      simp only [ObjCells, AreaCells, setW, h4, ↓reduceIte, List.length_set]
      rw [← ConLecheX86.WordArrays.words_set c.IA.b c.IA.W i hi v, ConLecheX86.WordArrays.ofNat_mul8]
      ac_rfl

omit [XHost] in
/-- A word array around cells `i` and `i + 1`. -/
theorem words_split2 (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i + 1 < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws.getD i 0#64) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ ws.getD (i + 1) 0#64) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64 + 8#64) ↦₆₄* ws.drop (i + 1 + 1)) := by
  rw [ConLecheX86.WordArrays.words_split a ws i (by omega), ConLecheX86.WordArrays.ofNat_mul8,
    List.drop_eq_getElem_cons hi, pointsToWords64_cons]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

omit [XHost] in
/-- The two cells `i`, `i + 1` written. -/
theorem words_set2 (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i + 1 < ws.length)
    (v0 v1 : BitVec 64) :
    (a ↦₆₄* (ws.set i v0).set (i + 1) v1) = (a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ v0) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ v1) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64 + 8#64) ↦₆₄* ws.drop (i + 1 + 1)) := by
  have hl : i + 1 < ((ws.set i v0).set (i + 1) v1).length := by simp only [List.length_set]; exact hi
  rw [words_split2 a _ i hl]
  have e1 : ((ws.set i v0).set (i + 1) v1).take i = ws.take i := by
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  have e2 : ((ws.set i v0).set (i + 1) v1).getD i 0#64 = v0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show i + 1 ≠ i by omega),
      List.getElem?_set_self (show i < ws.length by omega), Option.getD_some]
  have e3 : ((ws.set i v0).set (i + 1) v1).getD (i + 1) 0#64 = v1 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (show i + 1 < (ws.set i v0).length by
      simp only [List.length_set]; exact hi), Option.getD_some]
  have e4 : ((ws.set i v0).set (i + 1) v1).drop (i + 1 + 1) = ws.drop (i + 1 + 1) := by
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  rw [e1, e2, e3, e4]

/-- `pi_natlist`'s ghost values at words `i`, `i + 1` of kind `k`'s area (the cursor `p`, the line `L`). -/
def nlArgs (p : BitVec 64) (L : List (BitVec 8)) (S : BitVec 64) (k : Nat) (c : Cells) (i : Nat) :
    NatList.Args :=
  ⟨p, L, (areaOf k c).b + BitVec.ofNat 64 (8 * i), (areaOf k c).W.getD i 0#64, (areaOf k c).W.getD (i + 1) 0#64,
    S, c.LA.b, c.LA.W, c.LA.n, c.fuel⟩

/-- **`pi_natlist`'s cells** out of the reader's cells (the row's two words, LISTBUF with its top and limit
words, the fuel word), and back after its return. -/
theorem objCells_nl (S : BitVec 64) (k : Nat) (c : Cells) {i : Nat} (hi : i + 1 < (areaOf k c).W.length)
    (p : BitVec 64) (L : List (BitVec 8)) :
    ∃ F, ObjCells S c = NatList.Cells (nlArgs p L S k c i) ((areaOf k c).W.getD i 0#64)
        ((areaOf k c).W.getD (i + 1) 0#64) c.LA.W c.LA.n c.fuel ∗ F ∧
      ∀ xs f, c.LA.n + xs.length ≤ c.LA.W.length →
        ObjCells S (nlCells k c i xs f) = NatList.Cells (nlArgs p L S k c i)
          (c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)) (BitVec.ofNat 64 xs.length) (NatList.put c.LA.W c.LA.n xs)
          (c.LA.n + xs.length) f ∗ F := by
  by_cases h4 : k = 4
  · subst h4
    have hA : areaOf 4 c = c.RA := by simp [areaOf]
    rw [hA] at hi
    refine ⟨((S + 56#64) ↦₆₄ c.slim) ∗ AreaCells S 784 792 c.IA ∗ ((c.RA.b ↦₆₄* c.RA.W.take i) ∗
        ((c.RA.b + BitVec.ofNat 64 (8 * i) + 8#64 + 8#64) ↦₆₄* c.RA.W.drop (i + 1 + 1)) ∗
        ((S + BitVec.ofNat 64 808) ↦₆₄ (c.RA.b + BitVec.ofNat 64 (8 * c.RA.n))) ∗
        ((S + BitVec.ofNat 64 816) ↦₆₄ (c.RA.b + BitVec.ofNat 64 (8 * c.RA.W.length)))), ?_, ?_⟩
    · simp only [ObjCells, AreaCells, NatList.Cells, nlArgs, hA]
      rw [words_split2 c.RA.b c.RA.W i hi]
      ac_rfl
    · intro xs f hroom
      simp only [ObjCells, AreaCells, NatList.Cells, nlArgs, nlCells, setW, hA, ↓reduceIte, List.length_set,
        NatList.put_length hroom]
      rw [words_set2 c.RA.b c.RA.W i hi]
      ac_rfl
  · have hA : areaOf k c = c.IA := by simp [areaOf, h4]
    rw [hA] at hi
    refine ⟨((S + 56#64) ↦₆₄ c.slim) ∗ AreaCells S 808 816 c.RA ∗ ((c.IA.b ↦₆₄* c.IA.W.take i) ∗
        ((c.IA.b + BitVec.ofNat 64 (8 * i) + 8#64 + 8#64) ↦₆₄* c.IA.W.drop (i + 1 + 1)) ∗
        ((S + BitVec.ofNat 64 784) ↦₆₄ (c.IA.b + BitVec.ofNat 64 (8 * c.IA.n))) ∗
        ((S + BitVec.ofNat 64 792) ↦₆₄ (c.IA.b + BitVec.ofNat 64 (8 * c.IA.W.length)))), ?_, ?_⟩
    · simp only [ObjCells, AreaCells, NatList.Cells, nlArgs, hA]
      rw [words_split2 c.IA.b c.IA.W i hi]
      ac_rfl
    · intro xs f hroom
      simp only [ObjCells, AreaCells, NatList.Cells, nlArgs, nlCells, setW, hA, h4, ↓reduceIte,
        List.length_set, NatList.put_length hroom]
      rw [words_set2 c.IA.b c.IA.W i hi]
      ac_rfl

/-! ## The descriptor in memory -/

/-- A descriptor: its four head words and its rows. -/
theorem desc_split (k : Nat) :
    (descAddr k ↦₆₄ᵣ* descWords k) =
      (descAddr k ↦₆₄ᵣ* (descWords k).take 4) ∗ ((descAddr k + 32#64) ↦₆₄ᵣ* rowsW k) := by
  have hl : ((descWords k).take 4).length = 4 := by rw [List.length_take, descWords_length]; omega
  conv => lhs; rw [← List.take_append_drop 4 (descWords k)]
  rw [ConLecheX86.WordArrays.pointsToWords64RO_append, hl]
  rfl

/-- The descriptor of kind `k` out of the descriptors, as an equality. -/
theorem descImg_eq {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    ∃ F, DescImg = (descAddr k ↦₆₄ᵣ* descWords k) ∗ F := by
  unfold DescImg
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗ (descAddr 4 ↦₆₄ᵣ* descWords 4) ∗
      (descAddr 5 ↦₆₄ᵣ* descWords 5), by ac_rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 4 ↦₆₄ᵣ* descWords 4) ∗
      (descAddr 5 ↦₆₄ᵣ* descWords 5), by ac_rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗
      (descAddr 5 ↦₆₄ᵣ* descWords 5), by ac_rfl⟩
  · exact ⟨(descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗
      (descAddr 4 ↦₆₄ᵣ* descWords 4), by ac_rfl⟩

/-- `pi_key`'s rows out of the descriptors. -/
theorem descImg_key {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    ∃ F, DescImg = ((descAddr k + 32#64) ↦₆₄ᵣ* rowsW k) ∗ F := by
  obtain ⟨F, hF⟩ := descImg_eq hk1 hk5
  exact ⟨(descAddr k ↦₆₄ᵣ* (descWords k).take 4) ∗ F, by
    rw [hF, desc_split, SepProp.sepConj_assoc, SepProp.sepConj_left_comm]⟩

/-- The descriptor of kind `k` out of a memory that holds the descriptors. -/
theorem desc_in {P F : SepProp} {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (h : P ⊢ DescImg ∗ F) :
    ∃ G, P ⊢ (descAddr k ↦₆₄ᵣ* descWords k) ∗ G := by
  obtain ⟨G, hG⟩ := descImg_eq hk1 hk5
  rw [hG, SepProp.sepConj_assoc] at h
  exact ⟨G ∗ F, h⟩

/-- The rows of kind `k`'s descriptor out of a memory that holds the descriptors. -/
theorem rows_in {P F : SepProp} {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (h : P ⊢ DescImg ∗ F) :
    ∃ G, P ⊢ ((descAddr k + 32#64) ↦₆₄ᵣ* rowsW k) ∗ G := by
  obtain ⟨G, hG⟩ := descImg_key hk1 hk5
  rw [hG, SepProp.sepConj_assoc] at h
  exact ⟨G ∗ F, h⟩

/-- **A load of `w.bytes` bytes at byte `off` of word `i` of a read-only word list** (the value the window gives). -/
theorem rdRO_at {Q F : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (i off : Nat) (w : Width)
    (h : Q ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hi : i < W.length) (hoff : off + w.bytes ≤ 8) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * i + off)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((W.getD i 0#64 >>> (8 * off)).setWidth w.bits) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a W i hi, ConLecheX86.WordArrays.ofNat_mul8,
    SepProp.sepConj_assoc, SepProp.sepConj_assoc, SepProp.sepConj_left_comm] at h
  have r := MemRd.of_pts64RO_at (off := off) (w := w) h hoff
  rw [wordOfBytes_bytesW64 _ off w hoff] at r
  have ea : a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 off = addr := by
    rw [haddr, BitVec.ofNat_add, BitVec.add_assoc]
  rw [ea] at r
  exact r

/-! ## The reader's access facts after the callees -/

/-- The access facts depend on the areas' bases and capacities only. -/
theorem objAcc_of {S : BitVec 64} {c c' : Cells} (h : ObjAcc S c)
    (hL : c'.LA.b = c.LA.b ∧ c'.LA.W.length = c.LA.W.length)
    (hI : c'.IA.b = c.IA.b ∧ c'.IA.W.length = c.IA.W.length)
    (hR : c'.RA.b = c.RA.b ∧ c'.RA.W.length = c.RA.W.length) : ObjAcc S c' := by
  obtain ⟨h1, h2, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨d1, d2⟩, h6⟩ := h
  refine ⟨h1, h2, ⟨?_, a2⟩, ⟨?_, b2⟩, ⟨?_, d2⟩, h6⟩
  · rw [hL.1, hL.2]; exact a1
  · rw [hI.1, hI.2]; exact b1
  · rw [hR.1, hR.2]; exact d1

theorem objAcc_tr {S : BitVec 64} {k o : Nat} {c c' : Cells} (h : ObjAcc S c) (htr : Tr k o c c') :
    ObjAcc S c' := by
  obtain ⟨-, hL, hI, hR, -⟩ := htr
  exact objAcc_of h ⟨hL.1, hL.2.1⟩ ⟨hI.1, hI.2.1⟩ ⟨hR.1, hR.2.1⟩

/-! ## The outcomes -/

omit [XHost] in
theorem any_frame {Q R : SepProp} : (Q ∗ R) ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- A jump to one of the three exits: the contract's end, the caller's frame unchanged. -/
theorem ob_rej {r : Nat} {x : OArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    (objC r).Outcome (dObj r) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-- A callee's give-up exit: the contract's end, the caller's frame unchanged. -/
theorem ob_end {r : Nat} {x : OArgs} {R : SepProp} {ra : Int64} {t c st : MachineData} {a : Int64}
    {F : SepProp} (he : GiveUpAt c a st) (h14 : c.regs.r14 = t.regs.r14) (h15 : c.regs.r15 = t.regs.r15)
    (hkc : Kept t c) (hm : st.dmem ⊨ anyHeap ∗ F) (hF : anyHeap ∗ F ⊢ anyHeap ∗ R) :
    (objC r).Outcome (dObj r) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨he.1, he.2.1.trans h14, he.2.2.1.trans h15, he.2.2.2.1,
    ConLecheX86.Prove.Exit.kept_trans hkc he.2.2.2.2⟩, SepProp.Satisfies.mono hF hm⟩

omit [XHost] in
/-- Eight bytes beside a region of `2 ^ 64` bytes or more: no memory. -/
theorem region_big_false {a b : BitVec 64} {n : Nat} {Q : SepProp} {m : Mem 64} (hn : 2 ^ 64 ≤ n)
    (h : m ⊨ memRegion a 8 ∗ memRegion b n ∗ Q) : False := by
  obtain ⟨hp, hh, -⟩ := h
  obtain ⟨h1, h2, hd, -, ⟨f, hf⟩, hq⟩ := hh
  obtain ⟨h3, h4, -, e2, ⟨g, hg⟩, -⟩ := hq
  have c := hd.1 a
  have hf' : h1 = regionHeap a 8 f := hf
  have hg' : h3 = regionHeap b n g := hg
  subst hf' hg' e2
  have i1 : InRegion a 8 a := by simp [InRegion]
  have i2 : InRegion b n a := by
    simp only [InRegion]; have := (a - b).isLt; omega
  simp only [regionHeap, Heap.union, i1, i2, ↓reduceIte, Heap.CellDisjoint] at c
  simp at c

/-- A return of `pi_obj`: what the contract's outcome asks, from the result and the memory. -/
theorem ob_ret {r : Nat} {x : OArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (cf : Cells)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : ObjRes x st.regs.rdx.toBitVec cf)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dObj r)) (dObj r) ∗
      (((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S cf) ∗ R)) :
    (objC r).Outcome (dObj r) x R ra t ⟨st, ra⟩ := by
  by_cases hd : dObj r ≤ 2 ^ 64
  · refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
    apply sysv_ret_mem hd
    refine SepProp.Satisfies.mono ?_ hm
    refine SepProp.sepConj_mono (SepProp.entails_refl _)
      (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
    simp only [objC]
    exact X86WP.Heap.Entails.sepExists_right cf (SepProp.pure_intro hres)
  · exact (region_big_false (by omega) hm).elim

end ConLecheX86.Prove.F1.PiObj
