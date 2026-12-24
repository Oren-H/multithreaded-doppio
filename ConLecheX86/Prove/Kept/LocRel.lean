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

end ConLecheX86.Prove.Kept
