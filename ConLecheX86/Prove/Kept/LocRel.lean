import ConLecheX86.M3k.Model
import ConLecheX86.Prove.Kept.LmPutC

open Kraken.X64

namespace ConLecheX86.Prove.Kept

open ConLecheX86.Model (LWay RState)

/-- **The generation's width in the key word**: bits 35..63. Named once, so that a change of the packing is a
change of one definition. -/
def LM_GEN_BITS : Nat := 29

/-- The generation at which `ovl_push` gives up before any write (`ovl_push.s:66`). -/
def LM_GEN_LIMIT : Nat := 2 ^ 28

/-- The overlay count at which `ovl_push` gives up before any write (`ovl_push.s:64`). -/
def C_OVL : Nat := 2 ^ 20

def keyOf (h sid g : Nat) : BitVec 64 := BitVec.ofNat 64 (h + 2 ^ 32 * sid + 2 ^ 35 * g)

theorem keyOf_eq (l : LImg) (sid h : Nat) : l.key sid h = keyOf h sid l.gen := rfl

theorem keyOf_wrap : keyOf 0 0 (2 ^ LM_GEN_BITS) = keyOf 0 0 0 := by
  simp [keyOf, LM_GEN_BITS]

/-- **The bound is sufficient.** Inside it the three fields determine the word. This is the one fact the tie
below needs, and the reason `LocRel` carries `gen_lt`. -/
theorem keyOf_inj {h sid g h' sid' g' : Nat}
    (hh : h < 2 ^ 32) (hs : sid < 8) (hg : g < 2 ^ LM_GEN_BITS)
    (hh' : h' < 2 ^ 32) (hs' : sid' < 8) (hg' : g' < 2 ^ LM_GEN_BITS)
    (he : keyOf h sid g = keyOf h' sid' g') : h = h' ∧ sid = sid' ∧ g = g' := by
  have hlt : ∀ a b c : Nat, a < 2 ^ 32 → b < 8 → c < 2 ^ LM_GEN_BITS →
      a + 2 ^ 32 * b + 2 ^ 35 * c < 2 ^ 64 := by
    intro a b c ha hb hc; simp only [LM_GEN_BITS] at hc; omega
  have e := congrArg BitVec.toNat he
  rw [keyOf, keyOf, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hlt _ _ _ hh hs hg), Nat.mod_eq_of_lt (hlt _ _ _ hh' hs' hg')] at e
  simp only [LM_GEN_BITS] at hg hg'
  omega

/-- **No live key is the zero word.** With `1 ≤ g` the generation contributes a nonzero multiple of `2 ^ 35`,
and the other two fields together stay below `2 ^ 35`, so the key lies in `[2 ^ 35, 2 ^ 64)`. This is what lets
`wayOf` read a zero word as the empty way while the machine compares it like any other: an empty way cannot
collide with a live key. It is the second place `LocRel`'s generation clauses are used, beside `keyOf_inj`. -/
theorem keyOf_ne_zero {h sid g : Nat} (hh : h < 2 ^ 32) (hs : sid < 8)
    (hg : g < 2 ^ LM_GEN_BITS) (hp : 1 ≤ g) : keyOf h sid g ≠ 0#64 := by
  have hlt : h + 2 ^ 32 * sid + 2 ^ 35 * g < 2 ^ 64 := by
    simp only [LM_GEN_BITS] at hg; omega
  have hne : h + 2 ^ 32 * sid + 2 ^ 35 * g ≠ 0 := by omega
  intro he
  have e := congrArg BitVec.toNat he
  rw [keyOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at e
  exact hne (by simpa using e)

namespace LImg

def wayOf (kw vw : BitVec 64) : Option LWay :=
  if kw = 0#64 then none
  else some ⟨X86WP.Heap.fld kw.toNat 0 32, X86WP.Heap.fld kw.toNat 32 3,
             X86WP.Heap.fld vw.toNat 0 32, X86WP.Heap.fld kw.toNat 35 LM_GEN_BITS⟩

/-- Set `j` of the machine as the model's set: way 0 is words `4j`, `4j + 1` and way 1 words `4j + 2`,
`4j + 3` -- `lm_get.s:35-42` reads them at byte offsets 0, 8 and 16, 24 of the 32-byte set. `none` when both
ways are empty, as `PairImg.decSet` has it. -/
def decSet (l : LImg) (j : Nat) : Option (Option LWay × Option LWay) :=
  if l.word (4 * j) = 0#64 ∧ l.word (4 * j + 2) = 0#64 then none
  else some (wayOf (l.word (4 * j)) (l.word (4 * j + 1)),
             wayOf (l.word (4 * j + 2)) (l.word (4 * j + 3)))

end LImg

structure LocRel (s : RState) (l : LImg) : Prop where
  ok : LOK l
  lg : l.lg = s.localLog
  gen : l.gen = s.lgen
  gen_lt : s.lgen < 2 ^ LM_GEN_BITS
  gen_pos : 1 ≤ s.lgen
  sets : ∀ j, j < 2 ^ l.lg → s.loc[j]? = l.decSet j
  big : ∀ j, 2 ^ l.lg ≤ j → s.loc[j]? = none

/-- **The generation bound as the overlay invariant gives it**: the form a caller discharges
`LocRel.gen_lt` from, where the generation cell lives beside the overlay count. -/
theorem gen_lt_of_sum {g n : Nat} (h : g + n ≤ LM_GEN_LIMIT + C_OVL) : g < 2 ^ LM_GEN_BITS := by
  simp only [LM_GEN_LIMIT, C_OVL, LM_GEN_BITS] at *; omega

end ConLecheX86.Prove.Kept
