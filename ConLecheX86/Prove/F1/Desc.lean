import ConLecheX86.Prove.F1.PiDesc
import X86WP.Heap.Narrow
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP.Heap X86WP.Mech

namespace ConLecheX86.Prove.F1.Desc

/-- One row of a descriptor: the key's PACK (`lo`, `hi`), its seen bit, the value kind (1 NAT, 2 BOOL, 3 NATLIST,
4 OBJLIST), the field's first word in the block, the element kind of an OBJLIST (else 0), the kind of the NAT or of the NATLIST's
numbers (1 the number of a name, 2 of a level, 3 of an expression, 0 a plain number). -/
structure Row where
  lo : Nat
  hi : Nat
  bit : Nat
  vk : Nat
  off : Nat
  sub : Nat
  kd : Nat
  deriving DecidableEq, Repr

/-- A descriptor: the number of rows, the required mask, the block's size in words, the rows. -/
structure Tab where
  m : Nat
  req : Nat
  words : Nat
  rows : List Row
  deriving DecidableEq, Repr

/-- A row as four words: `.quad lo`, `.quad hi`, `.long bit; .byte vk, off, sub, kd`, `.quad 0`. -/
def rowWords (r : Row) : List (BitVec 64) :=
  [BitVec.ofNat 64 r.lo, BitVec.ofNat 64 r.hi,
    BitVec.ofNat 64 (r.bit + 2 ^ 32 * r.vk + 2 ^ 40 * r.off + 2 ^ 48 * r.sub + 2 ^ 56 * r.kd), 0#64]

/-- A descriptor as words: the four head words, then the rows. -/
def tabWords (t : Tab) : List (BitVec 64) :=
  [BitVec.ofNat 64 t.m, BitVec.ofNat 64 t.req, BitVec.ofNat 64 t.words, 0#64] ++ t.rows.flatMap rowWords

/-- `pi_desc__tab_type` (pi_desc.s). -/
def tabType : Tab where
  m := 16
  req := 2039
  words := 20
  rows := [
    ⟨0x616c6c, 0x300000000000000, 1, 3, 1, 0, 1⟩,
    ⟨0x63746f7273, 0x500000000000000, 2, 3, 3, 0, 1⟩,
    ⟨0x6973526563, 0x500000000000000, 4, 2, 5, 0, 0⟩,
    ⟨0x65666c6578697665, 0xb00000000697352, 8, 2, 6, 0, 0⟩,
    ⟨0x6973556e73616665, 0x800000000000000, 16, 2, 7, 0, 0⟩,
    ⟨0x656c506172616d73, 0xb000000006c6576, 32, 3, 8, 0, 1⟩,
    ⟨0x6e616d65, 0x400000000000000, 64, 1, 10, 0, 1⟩,
    ⟨0x6d496e6469636573, 0xa00000000006e75, 128, 1, 11, 0, 0⟩,
    ⟨0x756d4e6573746564, 0x90000000000006e, 256, 1, 12, 0, 0⟩,
    ⟨0x756d506172616d73, 0x90000000000006e, 512, 1, 13, 0, 0⟩,
    ⟨0x74797065, 0x400000000000000, 1024, 1, 14, 0, 3⟩,
    ⟨0x6469636174697665, 0xf6973496d707265, 2048, 2, 15, 0, 0⟩,
    ⟨0x69734b, 0x300000000000000, 4096, 2, 16, 0, 0⟩,
    ⟨0x6a656374696f6e73, 0xe0068617350726f, 8192, 2, 17, 0, 0⟩,
    ⟨0x686173457461, 0x600000000000000, 16384, 2, 18, 0, 0⟩,
    ⟨0x61726765456c696d, 0xc0000006861734c, 32768, 2, 19, 0, 0⟩]

/-- `pi_desc__tab_ctor` (pi_desc.s). -/
def tabCtor : Tab where
  m := 8
  req := 252
  words := 10
  rows := [
    ⟨0x63696478, 0x400000000000000, 1, 1, 1, 0, 0⟩,
    ⟨0x696e64756374, 0x600000000000000, 2, 1, 2, 0, 1⟩,
    ⟨0x6973556e73616665, 0x800000000000000, 4, 2, 3, 0, 0⟩,
    ⟨0x656c506172616d73, 0xb000000006c6576, 8, 3, 4, 0, 1⟩,
    ⟨0x6e616d65, 0x400000000000000, 16, 1, 6, 0, 1⟩,
    ⟨0x756d4669656c6473, 0x90000000000006e, 32, 1, 7, 0, 0⟩,
    ⟨0x756d506172616d73, 0x90000000000006e, 64, 1, 8, 0, 0⟩,
    ⟨0x74797065, 0x400000000000000, 128, 1, 9, 0, 3⟩]

/-- `pi_desc__tab_rec` (pi_desc.s). -/
def tabRec : Tab where
  m := 11
  req := 2047
  words := 15
  rows := [
    ⟨0x616c6c, 0x300000000000000, 1, 3, 1, 0, 1⟩,
    ⟨0x6973556e73616665, 0x800000000000000, 2, 2, 3, 0, 0⟩,
    ⟨0x6b, 0x100000000000000, 4, 2, 4, 0, 0⟩,
    ⟨0x656c506172616d73, 0xb000000006c6576, 8, 3, 5, 0, 1⟩,
    ⟨0x6e616d65, 0x400000000000000, 16, 1, 7, 0, 1⟩,
    ⟨0x6d496e6469636573, 0xa00000000006e75, 32, 1, 8, 0, 0⟩,
    ⟨0x756d4d696e6f7273, 0x90000000000006e, 64, 1, 9, 0, 0⟩,
    ⟨0x6d4d6f7469766573, 0xa00000000006e75, 128, 1, 10, 0, 0⟩,
    ⟨0x756d506172616d73, 0x90000000000006e, 256, 1, 11, 0, 0⟩,
    ⟨0x72756c6573, 0x500000000000000, 512, 4, 12, 4, 0⟩,
    ⟨0x74797065, 0x400000000000000, 1024, 1, 14, 0, 3⟩]

/-- `pi_desc__tab_rule` (pi_desc.s). -/
def tabRule : Tab where
  m := 3
  req := 7
  words := 4
  rows := [
    ⟨0x63746f72, 0x400000000000000, 1, 1, 1, 0, 1⟩,
    ⟨0x6e6669656c6473, 0x700000000000000, 2, 1, 2, 0, 0⟩,
    ⟨0x726873, 0x300000000000000, 4, 1, 3, 0, 3⟩]

/-- `pi_desc__tab_ind` (pi_desc.s). -/
def tabInd : Tab where
  m := 5
  req := 26
  words := 10
  rows := [
    ⟨0x616c6c, 0x300000000000000, 1, 3, 1, 0, 1⟩,
    ⟨0x63746f7273, 0x500000000000000, 2, 4, 3, 2, 0⟩,
    ⟨0x6973556e73616665, 0x800000000000000, 4, 2, 5, 0, 0⟩,
    ⟨0x72656373, 0x400000000000000, 8, 4, 6, 3, 0⟩,
    ⟨0x7479706573, 0x500000000000000, 16, 4, 8, 1, 0⟩]

/-- The descriptor of kind `k` (as `pi_desc` picks it: 1 TYPE, 2 CTOR, 3 REC, 4 RULE, anything else IND). -/
def tabOf (k : Nat) : Tab :=
  if k = 1 then tabType else if k = 2 then tabCtor else if k = 3 then tabRec else if k = 4 then tabRule
  else tabInd

/-- The words of the descriptor of kind `k`. -/
def descWords (k : Nat) : List (BitVec 64) := tabWords (tabOf k)

/-- Every row is four words. -/
theorem flatMap_rowWords_length (rs : List Row) : (rs.flatMap rowWords).length = 4 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [rowWords]; omega

theorem tabWords_length (t : Tab) : (tabWords t).length = 4 + 4 * t.rows.length := by
  simp only [tabWords, List.length_append, flatMap_rowWords_length]; rfl

/-- The tables are well formed: `m` rows. -/
theorem tabOf_m (k : Nat) : (tabOf k).rows.length = (tabOf k).m := by
  unfold tabOf; repeat (any_goals split)
  all_goals rfl

theorem descWords_length (k : Nat) : (descWords k).length = 4 + 4 * (tabOf k).m := by
  rw [descWords, tabWords_length, tabOf_m]

/-- Word 2 of a descriptor is its block size in words. -/
theorem descWords_get2 (k : Nat) : (descWords k).getD 2 0#64 = BitVec.ofNat 64 (tabOf k).words := by
  simp [descWords, tabWords]

/-- Word 0 of a descriptor is its number of rows. -/
theorem descWords_get0 (k : Nat) : (descWords k).getD 0 0#64 = BitVec.ofNat 64 (tabOf k).m := by
  simp [descWords, tabWords]

/-- Word 1 of a descriptor is its required mask. -/
theorem descWords_get1 (k : Nat) : (descWords k).getD 1 0#64 = BitVec.ofNat 64 (tabOf k).req := by
  simp [descWords, tabWords]

/-- The block sizes (words) of the element kinds of an object list. -/
theorem tabOf_words (k : Nat) :
    (tabOf k).words = if k = 1 then 20 else if k = 2 then 10 else if k = 3 then 15 else if k = 4 then 4 else 10 := by
  unfold tabOf; repeat (any_goals split)
  all_goals rfl

/-! ## Loads from a read-only word list -/

/-- A word load at word `j` of a read-only word list, at an address written as the rule computes it. -/
theorem rdRO {Q F : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat)
    (h : Q ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hj : j < W.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W64 (W.getD j 0#64) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a W j hj, ConLecheX86.WordArrays.ofNat_mul8,
    SepProp.sepConj_assoc, SepProp.sepConj_assoc, SepProp.sepConj_left_comm] at h
  exact haddr ▸ MemRd.of_pts64RO h

variable [XHost]

/-- **The five descriptors in memory**, read-only, each at its label. -/
def DescImg : SepProp :=
  (descAddr 1 ↦₆₄ᵣ* descWords 1) ∗ (descAddr 2 ↦₆₄ᵣ* descWords 2) ∗ (descAddr 3 ↦₆₄ᵣ* descWords 3) ∗
    (descAddr 4 ↦₆₄ᵣ* descWords 4) ∗ (descAddr 5 ↦₆₄ᵣ* descWords 5)

/-- **The five descriptors are readable.** -/
def DescAcc : Prop :=
  X86WP.RdOK (descAddr 1) (8 * (descWords 1).length) ∧ X86WP.RdOK (descAddr 2) (8 * (descWords 2).length) ∧
  X86WP.RdOK (descAddr 3) (8 * (descWords 3).length) ∧ X86WP.RdOK (descAddr 4) (8 * (descWords 4).length) ∧
  X86WP.RdOK (descAddr 5) (8 * (descWords 5).length)

/-- The table of a kind `k ∈ {1, .., 5}` out of `DescImg` (the rest is a frame). -/
theorem descImg_pick {k : Nat} (hk : 1 ≤ k ∧ k ≤ 5) :
    ∃ F, DescImg ⊢ (descAddr k ↦₆₄ᵣ* descWords k) ∗ F := by
  obtain ⟨h1, h5⟩ := hk
  unfold DescImg
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, SepProp.entails_refl _⟩
  all_goals exact ⟨_, by xent⟩

/-- The readability of the table of a kind `k ∈ {1, .., 5}`. -/
theorem descAcc_of {k : Nat} (hk : 1 ≤ k ∧ k ≤ 5) (h : DescAcc) :
    X86WP.RdOK (descAddr k) (8 * (descWords k).length) := by
  obtain ⟨h1, h5⟩ := hk
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

end ConLecheX86.Prove.F1.Desc
